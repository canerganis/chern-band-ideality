"""Free optimisation of T at fixed gap ratio on the honeycomb lattice.

Two sublattices at their physical positions. General two-band model with
nearest-neighbour inter-sublattice hopping (3 complex amplitudes) and
next-nearest sublattice-odd term (7 real numbers):

    h1 + i h2 = sum_i c_i exp(i k.d_i),   h3 = m0 + sum_i [al_i cos k.b_i + be_i sin k.b_i].

Checks whether the logarithmic growth of T/r found for the Haldane-type
bubble family (honey.py) survives when all 13 parameters are free.

Usage: python honey_opt.py [L] [n]
"""
import json
import math
import sys

import numpy as np
import torch

import twoband as tb
from honey import AREA, Bv, D, G1, G2, K

torch.set_default_dtype(torch.float64)


def basis(L):
    u = (torch.arange(L) + 0.5) / L
    a, b = torch.meshgrid(u, u, indexing="ij")
    kx, ky = a * G1[0] + b * G2[0], a * G1[1] + b * G2[1]
    e = torch.stack([torch.exp(1j * (kx * d[0] + ky * d[1])) for d in D])
    ph = torch.stack([kx * bb[0] + ky * bb[1] for bb in Bv])
    return e, ph


def measure(theta, B):
    e, ph = B
    c = torch.complex(theta[0:3], theta[3:6])
    m0, al, be = theta[6], theta[7:10], theta[10:13]
    Dt, Bt = torch.tensor(D), torch.tensor(Bv)
    f = torch.einsum("i,ixy->xy", c, e)
    fx = torch.einsum("i,ixy->xy", c * 1j * Dt[:, 0], e)
    fy = torch.einsum("i,ixy->xy", c * 1j * Dt[:, 1], e)
    co, si = torch.cos(ph), torch.sin(ph)
    p = m0 + torch.einsum("i,ixy->xy", al, co) + torch.einsum("i,ixy->xy", be, si)
    px = torch.einsum("i,ixy->xy", -al * Bt[:, 0], si) + torch.einsum("i,ixy->xy", be * Bt[:, 0], co)
    py = torch.einsum("i,ixy->xy", -al * Bt[:, 1], si) + torch.einsum("i,ixy->xy", be * Bt[:, 1], co)
    h = torch.stack([f.real, f.imag, p])
    hx = torch.stack([fx.real, fx.imag, px])
    hy = torch.stack([fy.real, fy.imag, py])
    a = h.norm(dim=0)
    n = h / a
    nx = (hx - n * (n * hx).sum(0)) / a
    ny = (hy - n * (n * hy).sum(0)) / a
    E = AREA / (2 * math.pi) * 0.25 * ((nx**2).sum(0) + (ny**2).sum(0)).mean()
    deg = AREA / (2 * math.pi) * 0.5 * (n * torch.linalg.cross(nx, ny, dim=0)).sum(0).mean()
    amin = a.min() * ((a.min() / a) ** tb.P).mean() ** (-1 / tb.P)
    amax = a.max() * ((a / a.max()) ** tb.P).mean() ** (1 / tb.P)
    return E, deg, amin / amax, a.min() / a.max()


tb.measure = measure


def start(rho, t=-0.2):
    """Haldane-type family of honey.py written in the 13 parameters."""
    th = np.zeros(13)
    th[0:3] = rho
    kb = Bv @ K
    th[6] = 3 - rho**2 * 2.25 / 9
    th[7:10] = -np.cos(kb) + t * (-np.sin(kb))     # 1 - cos(phi) + t sin(phi), phi = k.b - K.b
    th[10:13] = -np.sin(kb) + t * np.cos(kb)
    return th


def main():
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    B, B2 = basis(L), basis(2 * L)
    theta = start(1.2)
    E, deg, _, r = measure(torch.tensor(theta), B2)
    print(f"start: deg={deg.item():+.4f} r={r.item():.4f} T={E.item()-abs(deg.item()):.4f}", flush=True)
    rows, r0 = [], 0.8 * r.item()
    for _ in range(n):
        theta = tb.solve(theta, r0, B)
        E, deg, _, r = measure(torch.tensor(theta), B2)
        T = E.item() - abs(deg.item())
        row = dict(r0=r0, r=r.item(), T=T, T_over_r=T / r.item(), deg=deg.item())
        rows.append(row)
        print(json.dumps(row), flush=True)
        r0 *= 0.6
    json.dump(rows, open("out_honey_opt.json", "w"), indent=1)


if __name__ == "__main__":
    main()
