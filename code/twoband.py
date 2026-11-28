"""Two-band ideality/gap trade-off, solved as a small constrained optimization.

H(k) = h(k).sigma, h a real 3-vector trigonometric polynomial with harmonics
|rx|,|ry| <= d (27 real parameters for d = 1). n = h/|h| is a map torus -> S^2.

    T = (1/8pi) * integral |grad n|^2 d^2k - |deg n|     (ideality deficit)
    r = min|h| / max|h|                                  (gap / bandwidth)

Solve  T*(r0) = min T  subject to  r >= r0, deg = 1, by SLSQP with exact
gradients, continuing downward in r0 from a known model. Independent of the
eigh-based code in ideal_deficit.py / tradeoff.py.

Usage: python twoband.py [d] [L]
"""
import json
import math
import sys

import numpy as np
import torch
from scipy.optimize import minimize

torch.set_default_dtype(torch.float64)
P = 60.0  # exponent of the smooth min / max used for the constraint


def basis(d, L):
    k = torch.arange(L) * 2 * math.pi / L
    kx, ky = torch.meshgrid(k, k, indexing="ij")
    fs, dx, dy = [torch.ones_like(kx)], [torch.zeros_like(kx)], [torch.zeros_like(kx)]
    for rx in range(-d, d + 1):
        for ry in range(-d, d + 1):
            if (rx > 0) or (rx == 0 and ry > 0):
                ph = kx * rx + ky * ry
                fs += [torch.cos(ph), torch.sin(ph)]
                dx += [-rx * torch.sin(ph), rx * torch.cos(ph)]
                dy += [-ry * torch.sin(ph), ry * torch.cos(ph)]
    return torch.stack(fs), torch.stack(dx), torch.stack(dy)


def measure(theta, B):
    f, fx, fy = B
    c = theta.reshape(3, f.shape[0])
    h = torch.einsum("am,mxy->axy", c, f)
    hx = torch.einsum("am,mxy->axy", c, fx)
    hy = torch.einsum("am,mxy->axy", c, fy)
    a = h.norm(dim=0)
    n = h / a
    nx = (hx - n * (n * hx).sum(0)) / a
    ny = (hy - n * (n * hy).sum(0)) / a
    E = 2 * math.pi * 0.25 * ((nx**2).sum(0) + (ny**2).sum(0)).mean()
    deg = 2 * math.pi * 0.5 * (n * torch.linalg.cross(nx, ny, dim=0)).sum(0).mean()
    amin = a.min() * ((a.min() / a) ** P).mean() ** (-1 / P)   # smooth lower estimate of min
    amax = a.max() * ((a / a.max()) ** P).mean() ** (1 / P)    # smooth upper estimate of max
    return E, deg, amin / amax, a.min() / a.max()


def solve(theta, r0, B):
    def f(x):
        t = torch.tensor(x, requires_grad=True)
        E, _, _, _ = measure(t, B)
        E.backward()
        return E.item(), t.grad.numpy()

    def g(x):
        t = torch.tensor(x, requires_grad=True)
        _, _, rs, _ = measure(t, B)
        v = rs - r0
        v.backward()
        return v.item(), t.grad.numpy()

    def dg(x):  # stay in the degree-1 sector
        t = torch.tensor(x, requires_grad=True)
        _, deg, _, _ = measure(t, B)
        v = deg.abs() - 0.97
        v.backward()
        return v.item(), t.grad.numpy()

    res = minimize(lambda x: f(x)[0], theta, jac=lambda x: f(x)[1], method="SLSQP",
                   constraints=[dict(type="ineq", fun=lambda x: g(x)[0], jac=lambda x: g(x)[1]),
                                dict(type="ineq", fun=lambda x: dg(x)[0], jac=lambda x: dg(x)[1]),
                                dict(type="eq", fun=lambda x: float(x @ x) - float(theta @ theta),
                                     jac=lambda x: 2 * x)],
                   options=dict(maxiter=600, ftol=1e-13))
    return res.x


def main():
    d = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    L = int(sys.argv[2]) if len(sys.argv) > 2 else 192
    B, B2 = basis(d, L), basis(d, 2 * L)
    nb = B[0].shape[0]
    names = [(0, 0, "1")]
    for rx in range(-d, d + 1):
        for ry in range(-d, d + 1):
            if (rx > 0) or (rx == 0 and ry > 0):
                names += [(rx, ry, "cos"), (rx, ry, "sin")]
    c = np.zeros((3, nb))
    ix = lambda rx, ry, t: names.index((rx, ry, t))
    # start: h = (sin kx, sin ky, 1 - cos kx - cos ky), degree 1, r = 1/3
    c[0, ix(1, 0, "sin")] = 1; c[1, ix(0, 1, "sin")] = 1
    c[2, 0] = 1; c[2, ix(1, 0, "cos")] = -1; c[2, ix(0, 1, "cos")] = -1
    theta = c.ravel()
    rng = np.random.default_rng(0)
    rows = []
    n = int(sys.argv[3]) if len(sys.argv) > 3 else 26
    up = len(sys.argv) > 4 and sys.argv[4] == "up"
    r0s = [0.33 + 0.03 * i for i in range(1, n + 1)] if up else [0.33 * 0.85**i for i in range(n)]
    for r0 in r0s:
        best = None
        for trial in range(2):
            x0 = theta + (0.0 if trial == 0 else 0.005) * rng.standard_normal(theta.shape) * np.abs(theta).max()
            x = solve(x0, r0, B)
            with torch.no_grad():
                E, deg, rs, r = measure(torch.tensor(x), B)
                E2, deg2, _, r2 = measure(torch.tensor(x), B2)
            if abs(abs(deg2.item()) - 1) > 1e-3:
                print(f"  r0={r0} trial {trial}: left the degree-1 sector (deg={deg2.item():.3f})")
                continue
            if best is None or E2.item() < best[0]:
                best = (E2.item(), r2.item(), abs(E.item() - E2.item()), x)
        if best is None:
            print(f"r0={r0}: no valid solution")
            if up:
                break
            continue
        E2, r2, err, theta = best
        row = dict(d=d, r0=r0, r=r2, T=E2 - 1, T_over_r=(E2 - 1) / r2, grid_err=err)
        rows.append(row)
        print(json.dumps(row), flush=True)
        np.save(f"out_twoband_d{d}_r{r0:.4f}.npy", theta)
    json.dump(rows, open(f"out_twoband_d{d}{'_up' if up else ''}.json", "w"), indent=1)


if __name__ == "__main__":
    main()
