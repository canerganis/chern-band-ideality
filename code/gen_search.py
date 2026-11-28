"""Light counterexample search aimed at the cases Theorem C does not cover (range 1).

Starts whose third component is close to a degenerate limit f (zero circle, rank 1
isolated zero, two zeros) are handed to the constrained optimiser of twoband.py at
fixed gap ratio r0.  A start is interesting only if it ends BELOW the baseline
(the explicit family of proof.md, optimised at the same r0).  A finite r value below
2/pi alone means nothing: the baseline itself is below 2/pi at finite r.

Usage: python gen_search.py [L]     (default L = 96, a few minutes on CPU)
"""
import math
import sys

import numpy as np
import torch

from twoband import basis, measure, solve

d = 1
L = int(sys.argv[1]) if len(sys.argv) > 1 else 96
B, B2 = basis(d, L), basis(d, 2 * L)
names = [(0, 0, "1")]
for rx in range(-d, d + 1):
    for ry in range(-d, d + 1):
        if (rx > 0) or (rx == 0 and ry > 0):
            names += [(rx, ry, "cos"), (rx, ry, "sin")]
nb = len(names)


def coef(terms):
    """terms: list of (rx, ry, 'cos'|'sin'|'1', value); folds (rx,ry) to the stored half."""
    c = np.zeros(nb)
    for rx, ry, t, v in terms:
        if t == "1":
            c[0] += v
            continue
        if not ((rx > 0) or (rx == 0 and ry > 0)):
            rx, ry = -rx, -ry
            v = v if t == "cos" else -v
        c[names.index((rx, ry, t))] += v
    return c


def model(q1, q2, f):
    return np.concatenate([coef(q1), coef(q2), coef(f)])


def starts(rho, mu):
    b = 11 / 32
    sxcy = [(1, 1, "sin", 0.5), (1, -1, "sin", 0.5)]      # sin kx cos ky
    sycx = [(1, 1, "sin", 0.5), (1, -1, "sin", -0.5)]     # sin ky cos kx
    cxcy = [(1, 1, "cos", 0.5), (1, -1, "cos", 0.5)]      # cos kx cos ky
    out = {}
    out["baseline (explicit family)"] = model(
        [(1, 0, "sin", rho * (1 - b))] + [(a, c, t, rho * b * v) for a, c, t, v in sxcy],
        [(0, 1, "sin", rho * (1 - b))] + [(a, c, t, rho * b * v) for a, c, t, v in sycx],
        [(0, 0, "1", 1.5 - mu), (1, 0, "cos", -0.5), (0, 1, "cos", -0.5)] + [(a, c, t, -0.5 * v) for a, c, t, v in cxcy])
    for eps in (0.2, 0.05):
        # f -> (1 - cos kx)/2 : zero circle kx = 0
        out[f"zero circle, eps={eps}"] = model(
            [(1, 0, "sin", rho)], [(0, 1, "sin", rho)],
            [(0, 0, "1", 0.5 + eps - mu), (1, 0, "cos", -0.5), (0, 1, "cos", -eps)])
        # f -> (1-cos kx)(1-cos ky)/4 + eps (1 - cos(kx-ky)) : zero lines for eps=0, rank 1 Hessian zero for eps>0
        out[f"rank 1 zero, eps={eps}"] = model(
            [(1, 0, "sin", rho)], [(0, 1, "sin", rho)],
            [(0, 0, "1", 0.25 + eps - mu), (1, 0, "cos", -0.25), (0, 1, "cos", -0.25), (1, -1, "cos", -eps)]
            + [(a, c, t, 0.25 * v) for a, c, t, v in cxcy])
    for c in (0.3, 0.1):
        # two Morse zeros with cancelling residues (gen_twozero.py, part A)
        out[f"two zeros, c={c}"] = model(
            [(1, 0, "sin", rho)], [(0, 1, "sin", rho)],
            [(0, 0, "1", 0.5 - mu + c / 2), (1, 0, "cos", -c / 4), (0, 1, "cos", -c / 4)]
            + [(a, cc, t, -0.5 * v) for a, cc, t, v in cxcy])
    return out


def report(x):
    with torch.no_grad():
        E2, deg2, _, r2 = measure(torch.tensor(x), B2)
    return E2.item() - abs(deg2.item()), deg2.item(), r2.item()


if __name__ == "__main__":
    print(f"range 1, L={L}; 2/pi = {2 / math.pi:.5f}, 31/48 = {31 / 48:.5f}")
    for r0, rho in ((0.04, 0.4), (0.02, 0.28)):
        print(f"r0 = {r0}")
        for name, th in starts(rho, rho**2 / 2).items():
            T0, deg0, rr0 = report(th)
            line = f"  {name:28s} start: deg={deg0:+.3f} r={rr0:.4f} T={T0:.4f}"
            if abs(abs(deg0) - 1) > 1e-2:
                print(line + "  (start not in the degree 1 sector, skipped)", flush=True)
                continue
            x = solve(th, r0, B)
            T, deg, r = report(x)
            ok = abs(abs(deg) - 1) < 1e-3
            print(line + f" | end: deg={deg:+.4f} r={r:.5f} T={T:.5f} T/r={T / r:.4f}" + ("" if ok else "  INVALID"), flush=True)
