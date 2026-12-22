"""Remeasure every stored two orbital model used in the many-body section, from its coefficient file.

usage: python model_table.py
For each file: Chern number, T, int F^2, r = min|h|/max|h| on grids 256 and 512, and for bosons at nu = 1/2 on 3x4
(N = 6, on-site U = 1, flat band limit) E0/N, spread and gap. File format: Z[0], Z[1] of shape (3, 9), cosine and sine
coefficients of h_1, h_2, h_3 for the harmonics (m, n), m, n in -1..1, n running fastest.
"""
import math, time
import numpy as np
import numba as nb
import fci_boson as B

nb.set_num_threads(4)
SIG = [np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, -1j], [1j, 0]], dtype=complex),
       np.array([[1, 0], [0, -1]], dtype=complex)]
ms = [(m, n) for m in range(-1, 2) for n in range(-1, 2)]
FILES = [f"out_frontier_d1_F{x}.npy" for x in ("3.2", "2.2", "1.7", "1.35", "1.2")] + \
        [f"out_off_T{x}.npy" for x in ("0.31_F3.2", "0.31_F4.5", "0.31_F6.5", "0.3_F3.2", "0.45_F3.2", "0.7_F3.2")]


def geometry(Z, L):
    k = 2 * math.pi * np.arange(L) / L
    x, y = np.meshgrid(k, k, indexing="ij")
    h, hx, hy = np.zeros((3, L, L)), np.zeros((3, L, L)), np.zeros((3, L, L))
    for i, (m, n) in enumerate(ms):
        c, s = np.cos(m * x + n * y), np.sin(m * x + n * y)
        for a in range(3):
            h[a] += Z[0][a, i] * c + Z[1][a, i] * s
            d = -Z[0][a, i] * s + Z[1][a, i] * c
            hx[a] += m * d
            hy[a] += n * d
    e = np.sqrt((h * h).sum(0))
    v = h / e
    vx, vy = (hx - v * (v * hx).sum(0)) / e, (hy - v * (v * hy).sum(0)) / e
    dA = (2 * math.pi / L) ** 2
    F = (v * np.cross(vx, vy, axis=0)).sum(0) / 2
    C = F.sum() * dA / (2 * math.pi)
    T = ((vx**2).sum() + (vy**2).sum()) / 4 * dA / (2 * math.pi) - abs(C)
    return C, T, (F * F).sum() * dA, e.min() / e.max()


for f in FILES:
    t0 = time.time()
    Z = np.load(f)
    (C, T, F2, r), (_, T1, F21, r1) = geometry(Z, 512), geometry(Z, 256)

    def hf(kx, ky):
        H = np.zeros((2, 2), dtype=complex)
        for i, (m, n) in enumerate(ms):
            c, s = math.cos(m * kx + n * ky), math.sin(m * kx + n * ky)
            for a in range(3):
                H += (Z[0][a, i] * c + Z[1][a, i] * s) * SIG[a]
        return H

    P = B.Projected(hf, 0, 3, 4, B.onsite_terms(2, 1.0))
    E0, spread, gap, s = B.report(P.spectrum(6, nev=3), 4, nshow=3)
    print(f"{f}: C={C:+.5f} T={T:.5f} ({T1 - T:+.0e}) intF2={F2:.4f} ({F21 - F2:+.0e}) sigmaF={math.sqrt(F2 - 1):.3f} "
          f"r={r:.4f} ({r1 - r:+.0e}) | E0/N={E0 / 6:.6f} spread={spread:.5f} gap={gap:.5f} {s} {time.time() - t0:.0f}s", flush=True)
