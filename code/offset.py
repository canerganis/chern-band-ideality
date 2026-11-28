"""Does moving the two orbitals apart improve the trade-off?

Square lattice, two bands, range 1. Orbital 2 sits at displacement delta from
orbital 1. In the physical (position-aware) convention the Bloch vector is
n~(k) = R_z(k.delta) n(k), so

    tr g~ = (1/4) sum_mu [ |d_mu n|^2 + 2 delta_mu (n1 d_mu n2 - n2 d_mu n1)
                           + delta_mu^2 (n1^2 + n2^2) ].

The Chern number and the spectrum do not depend on delta. This minimises T
over the 27 hopping parameters and delta at fixed gap ratio, from several
starting displacements, and compares with delta = 0.

Usage: python offset.py [L]
"""
import json
import math
import sys

import numpy as np
import torch

import twoband as tb

torch.set_default_dtype(torch.float64)
FREE = True


def measure(theta, B):
    f, fx, fy = B
    nb = f.shape[0]
    c, dl = theta[: 3 * nb].reshape(3, nb), theta[3 * nb:]
    if not FREE:
        dl = dl * 0
    h, hx, hy = (torch.einsum("am,mxy->axy", c, g) for g in (f, fx, fy))
    a = h.norm(dim=0)
    n = h / a
    nx = (hx - n * (n * hx).sum(0)) / a
    ny = (hy - n * (n * hy).sum(0)) / a
    perp = n[0] ** 2 + n[1] ** 2
    jx = n[0] * nx[1] - n[1] * nx[0]
    jy = n[0] * ny[1] - n[1] * ny[0]
    dens = (nx**2).sum(0) + (ny**2).sum(0) + 2 * (dl[0] * jx + dl[1] * jy) + (dl**2).sum() * perp
    E = 2 * math.pi * 0.25 * dens.mean()
    deg = 2 * math.pi * 0.5 * (n * torch.linalg.cross(nx, ny, dim=0)).sum(0).mean()
    amin = a.min() * ((a.min() / a) ** tb.P).mean() ** (-1 / tb.P)
    amax = a.max() * ((a / a.max()) ** tb.P).mean() ** (1 / tb.P)
    return E, deg, amin / amax, a.min() / a.max()


tb.measure = measure


def base():
    c = np.zeros((3, 9))
    names = [(0, 0, "1")]
    for rx in range(-1, 2):
        for ry in range(-1, 2):
            if (rx > 0) or (rx == 0 and ry > 0):
                names += [(rx, ry, "cos"), (rx, ry, "sin")]
    ix = lambda rx, ry, t: names.index((rx, ry, t))
    c[0, ix(1, 0, "sin")] = 1; c[1, ix(0, 1, "sin")] = 1
    c[2, 0] = 1; c[2, ix(1, 0, "cos")] = -1; c[2, ix(0, 1, "cos")] = -1
    return c.ravel()


def main():
    global FREE
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 96
    B, B2 = tb.basis(1, L), tb.basis(1, 2 * L)
    rng = np.random.default_rng(1)
    starts = [(0.0, 0.0), (0.5, 0.5), (0.5, 0.0), (0.25, 0.1), (1.0, 0.0), (0.3, -0.4)]
    out = []
    for r0 in (0.3, 0.15, 0.06):
        FREE = False
        x = tb.solve(np.concatenate([base(), [0.0, 0.0]]), r0, B)
        E, deg, _, r = measure(torch.tensor(x), B2)
        ref = dict(r0=r0, kind="same site", T=E.item() - abs(deg.item()), r=r.item())
        print(json.dumps(ref), flush=True)
        out.append(ref)
        FREE = True
        for d0 in starts:
            for rand in (False, True):
                h0 = x[:27] if not rand else base() + 0.3 * rng.standard_normal(27)
                try:
                    y = tb.solve(np.concatenate([h0, d0]), r0, B)
                except Exception as e:  # noqa: BLE001
                    print("  failed", d0, rand, e)
                    continue
                E, deg, _, r = measure(torch.tensor(y), B2)
                row = dict(r0=r0, kind="free offset", start=d0, random_h=rand, T=E.item() - abs(deg.item()),
                           r=r.item(), deg=deg.item(), delta=[float(y[27]), float(y[28])])
                print(json.dumps(row), flush=True)
                out.append(row)
    json.dump(out, open("out_offset.json", "w"), indent=1)


if __name__ == "__main__":
    main()
