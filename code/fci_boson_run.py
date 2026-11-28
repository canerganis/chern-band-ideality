"""Bosons at nu = 1/2 with on-site repulsion (U = 1), flat-band limit.

usage: python fci_boson_run.py model N1 N2 Np params
  model = two   : two-orbital range 1 family of proof.md, params = rho1,rho2,...
  model = three : three-orbital middle band (three_band.md), params = rho1,rho2,...
  model = front : frontier models out_frontier_d1_F{x}.npy, params = x1,x2,...
Prints T, sigma_F, the ground energy per particle, the twofold spread and the gap above it.
"""
import sys, time, math
import numpy as np
import numba as nb
import fci_ed as F
import fci_boson as B

nb.set_num_threads(6)
model, N1, N2, Np = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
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


for p in sys.argv[5].split(","):
    t0 = time.time()
    if model == "two":
        hf, band, norb = (lambda kx, ky, r=float(p): F.h_two(kx, ky, r)), 0, 2
    elif model == "three":
        hf, band, norb = (lambda kx, ky, r=float(p): F.h_three(kx, ky, r)), 1, 3
    else:
        hf, band, norb = front(np.load(f"out_frontier_d1_F{p}.npy")), 0, 2
    g = F.geometry(hf, band, 200)
    P = B.Projected(hf, band, N1, N2, B.onsite_terms(norb, 1.0))
    spec = P.spectrum(Np, nev=3)
    E0, spread, gap, s = B.report(spec, N2)
    print(f"{model} {p} {N1}x{N2} N={Np}: C={g['C']:+.2f} T={g['T']:.4f} sigmaF={g['sigF']:.3f} | E0={E0:.6f} "
          f"E0/N={E0/Np:.6f} spread2={spread:.6f} gap={gap:.6f} ratio={gap/max(spread,1e-12):.2f} {time.time()-t0:.0f}s", flush=True)
    print("   lowest:", s, flush=True)
