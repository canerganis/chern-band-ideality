"""Two-band trade-off T*(r) on the triangular lattice, nearest-neighbour hopping.

Same problem as twoband.py with a different lattice: harmonics exp(i k.R) for
R in {0, +-a1, +-a2, +-(a2-a1)}, a1 = (1,0), a2 = (1/2, sqrt(3)/2).
Reduced coordinates t_i = k.a_i in [0, 2pi). d/dkx = d1 + d2/2,
d/dky = (sqrt(3)/2) d2, d^2k = dt1 dt2 / (sqrt(3)/2).

The square-lattice argument gives, for this lattice, slope >= sqrt(3)/pi
(residue + Cauchy-Schwarz with BZ area 8 pi^2/sqrt(3), Bernstein along a1).

Usage: python tri.py [L] [n]
"""
import json
import math
import sys

import torch

import twoband as tb

torch.set_default_dtype(torch.float64)
S3 = math.sqrt(3) / 2
HARM = [(1, 0), (0, 1), (-1, 1)]


def basis(L):
    k = (torch.arange(L) + 0.5) * 2 * math.pi / L
    t1, t2 = torch.meshgrid(k, k, indexing="ij")
    fs, d1, d2 = [torch.ones_like(t1)], [torch.zeros_like(t1)], [torch.zeros_like(t1)]
    for r1, r2 in HARM:
        ph = t1 * r1 + t2 * r2
        fs += [torch.cos(ph), torch.sin(ph)]
        d1 += [-r1 * torch.sin(ph), r1 * torch.cos(ph)]
        d2 += [-r2 * torch.sin(ph), r2 * torch.cos(ph)]
    f, d1, d2 = torch.stack(fs), torch.stack(d1), torch.stack(d2)
    return f, d1 + d2 / 2, S3 * d2          # f, d/dkx, d/dky


def measure(theta, B):
    f, fx, fy = B
    c = theta.reshape(3, f.shape[0])
    h, hx, hy = (torch.einsum("am,mxy->axy", c, g) for g in (f, fx, fy))
    a = h.norm(dim=0)
    n = h / a
    nx = (hx - n * (n * hx).sum(0)) / a
    ny = (hy - n * (n * hy).sum(0)) / a
    area = 4 * math.pi**2 / S3                # BZ area in k
    E = area / (2 * math.pi) * 0.25 * ((nx**2).sum(0) + (ny**2).sum(0)).mean()
    deg = area / (2 * math.pi) * 0.5 * (n * torch.linalg.cross(nx, ny, dim=0)).sum(0).mean()
    amin = a.min() * ((a.min() / a) ** tb.P).mean() ** (-1 / tb.P)
    amax = a.max() * ((a / a.max()) ** tb.P).mean() ** (1 / tb.P)
    return E, deg, amin / amax, a.min() / a.max()


tb.measure = measure                          # reuse twoband.solve with this lattice


def start(rho):
    """h = (rho Re q, rho Im q, p - mu): p = sum_i (1 - cos t_i), q = sum_i a_i sin t_i."""
    ax = [1.0, 0.5, -0.5]                     # x, y components of a1, a2, a2 - a1
    ay = [0.0, S3, S3]
    c = torch.zeros(3, 7)
    c[2, 0] = 3 - 0.75 * rho**2
    for i in range(3):
        c[2, 1 + 2 * i] = -1.0
        c[0, 2 + 2 * i] = rho * ax[i]
        c[1, 2 + 2 * i] = rho * ay[i]
    return c.reshape(-1).numpy()


def main():
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 160
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    B, B2 = basis(L), basis(2 * L)
    rows = []
    for rho in (1.0, 0.5, 0.25):              # the hand family, for reference
        E, deg, _, r = measure(torch.tensor(start(rho)), B2)
        print(f"hand family rho={rho}: deg={deg.item():+.4f} r={r.item():.5f} T/r={(E.item()-abs(deg.item()))/r.item():.5f}", flush=True)
    theta = start(1.0)
    r0 = 0.30
    for i in range(n):
        theta = tb.solve(theta, r0, B)
        E, deg, _, r = measure(torch.tensor(theta), B2)
        T = E.item() - abs(deg.item())
        row = dict(r0=r0, r=r.item(), T=T, T_over_r=T / r.item(), deg=deg.item())
        rows.append(row)
        print(json.dumps(row), flush=True)
        r0 *= 0.8
    json.dump(rows, open("out_tri.json", "w"), indent=1)
    print("bound sqrt(3)/pi =", math.sqrt(3) / math.pi)


if __name__ == "__main__":
    main()
