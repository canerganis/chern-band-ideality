"""Discriminating tests for many_body.md (bosons, nu = 1/2, on-site U).

usage: python fci_boson_tests.py shift N1 N2 Np rho1,rho2,...   two-orbital family on the mesh shifted by (1/2, 1/2)
       python fci_boson_tests.py fluxctrl N1 N2 Np rho          flux insertion on the C = 0 control
       python fci_boson_tests.py off N1 N2 Np file1,file2,...   models from uncertainty_off.py (npy coefficient files)
"""
import sys, math
import numpy as np
import numba as nb
import fci_ed as F
import fci_boson as B

nb.set_num_threads(4)
mode, N1, N2, Np = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
SIG = [np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, -1j], [1j, 0]], dtype=complex),
       np.array([[1, 0], [0, -1]], dtype=complex)]
ms = [(m, n) for m in range(-1, 2) for n in range(-1, 2)]


def front(Z):
    def hf(kx, ky):
        H = np.zeros((2, 2), dtype=complex)
        for i, (m, n) in enumerate(ms):
            c, s = math.cos(m * kx + n * ky), math.sin(m * kx + n * ky)
            for a in range(3):
                H += (Z[0][a, i] * c + Z[1][a, i] * s) * SIG[a]
        return H
    return hf


def line(tag, hf, th=(0.0, 0.0), norb=2, band=0):
    P = B.Projected(hf, band, N1, N2, B.onsite_terms(norb, 1.0), th=th)
    E0, spread, gap, s = B.report(P.spectrum(Np, nev=3), N2)
    print(f"{tag}: E0/N={E0/Np:.6f} spread2={spread:.6f} gap={gap:.6f} | {s}", flush=True)


if mode == "shift":
    for p in sys.argv[5].split(","):
        rho = float(p); hf = lambda kx, ky: F.h_two(kx, ky, rho)
        line(f"rho={rho} theta=(0,0)    ", hf)
        line(f"rho={rho} theta=(.5,.5)  ", hf, th=(0.5, 0.5))
        line(f"rho={rho} theta=(.5,0)   ", hf, th=(0.5, 0.0))
elif mode == "fluxctrl":
    rho = float(sys.argv[5]); hf = lambda kx, ky: F.h_two(kx, ky, rho, mu=-rho ** 2 / 2)
    for i in range(0, 11, 2):
        line(f"C=0 control rho={rho} theta_y={i/5:.1f}", hf, th=(0.0, i / 5))
else:
    for f in sys.argv[5].split(","):
        hf = front(np.load(f))
        g = F.geometry(hf, 0, 200)
        line(f"{f} C={g['C']:+.2f} T={g['T']:.4f} sigmaF={g['sigF']:.3f} intF2={1+g['sigF']**2:.3f}", hf)
