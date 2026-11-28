"""ED along the frontier T_min(sigma_F) of two-orbital range d models (files from uncertainty_frontier.py).

usage: python fci_frontier.py d N1 N2 Np V target1,target2,...
Fermions at nu = Np/(N1 N2) in the lower band, flat-band limit, nearest-neighbour repulsion V (total density).
Prints geometry (T, sigma_F), the lowest levels with momenta, and the FCI triplet test against the
momenta found for the checkerboard model on the same cluster.
"""
import sys, time, math
import numpy as np
import numba as nb
import fci_ed as F

nb.set_num_threads(6)
d = int(sys.argv[1]); N1, N2, Np = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
V = float(sys.argv[5]); targets = sys.argv[6].split(",")
ms = [(m, n) for m in range(-d, d + 1) for n in range(-d, d + 1)]
SIG = [np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, -1j], [1j, 0]], dtype=complex),
       np.array([[1, 0], [0, -1]], dtype=complex)]


def make_h(Z):
    A, B = Z[0], Z[1]
    def hf(kx, ky):
        H = np.zeros((2, 2), dtype=complex)
        for i, (m, n) in enumerate(ms):
            c, s = math.cos(m * kx + n * ky), math.sin(m * kx + n * ky)
            for a in range(3):
                H += (A[a, i] * c + B[a, i] * s) * SIG[a]
        return H
    return hf


for tg in targets:
    t0 = time.time()
    hf = make_h(np.load(f"out_frontier_d{d}_F{tg}.npy"))
    g = F.geometry(hf, 0, 200)
    P = F.Projected(hf, 0, N1, N2, F.terms_colocated(2, 0.0, V))
    spec = P.spectrum(Np, nev=3)
    lv = sorted((e, K) for K, w in spec.items() for e in w)
    s3 = F.summarize(spec, N2, 3)
    print(f"target intF2={tg}: C={g['C']:+.2f} T={g['T']:.4f} sigmaF={g['sigF']:.3f} | E0={s3['E0']:.5f} "
          f"spread3={s3['spread']:.5f} gap3={s3['gap']:.5f} ratio={s3['gap']/max(s3['spread'],1e-12):.2f} "
          f"sectors={s3['sectors']} {time.time()-t0:.0f}s", flush=True)
    print("   lowest:", " ".join(f"({K//N2},{K%N2}){e:.4f}" for e, K in lv[:10]), flush=True)
