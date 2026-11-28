"""Qi Wu Zhang model at mass m, bosons at nu = 1/2: total-density on-site U against orbital-resolved on-site U.

usage: python fci_boson_qwz.py N1 N2 Np m
H = sin kx sx + sin ky sy + (m - cos kx - cos ky) sz, lower band.
Compares with Okuma and Mizoguchi (arXiv 2209.13215), who report no FCI-like state for m = 1 on 4x4.
"""
import sys
import numpy as np
import numba as nb
import fci_ed as F
import fci_boson as B

nb.set_num_threads(4)
N1, N2, Np, m = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
sx = np.array([[0, 1], [1, 0]], dtype=complex); sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
sz = np.array([[1, 0], [0, -1]], dtype=complex)
hq = lambda kx, ky: np.sin(kx) * sx + np.sin(ky) * sy + (m - np.cos(kx) - np.cos(ky)) * sz
hmod = lambda kx, ky: np.sin(kx) * sz + np.sin(ky) * sy + (m - np.cos(kx) - np.cos(ky)) * sx   # sx <-> sz
g = F.geometry(hq, 0, 200)
print(f"QWZ m={m}: C={g['C']:+.2f} T={g['T']:.4f} sigmaF={g['sigF']:.3f}")
for name, hf in (("QWZ", hq), ("modified QWZ (sx<->sz)", hmod)):
    for iname, terms in (("total density", B.onsite_terms(2, 1.0)),
                         ("orbital resolved", [(0, 0, (0, 0), 0.5), (1, 1, (0, 0), 0.5)])):
        P = B.Projected(hf, 0, N1, N2, terms)
        E0, spread, gap, s = B.report(P.spectrum(Np, nev=3), N2, nshow=5)
        print(f"{name}, {iname}: E0/N={E0/Np:.6f} spread2={spread:.6f} gap={gap:.6f} ratio={gap/max(spread,1e-12):.2f} | {s}", flush=True)
