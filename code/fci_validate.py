"""Validation of fci_ed.py on the checkerboard model, nu = 1/3, nearest-neighbour repulsion."""
import sys, time
import numpy as np
import numba as nb
import fci_ed as F

nb.set_num_threads(6)
for sign in (+1, -1):
    hf = lambda kx, ky: F.h_checker(kx, ky, t3=sign / (2 + 2 * F.SQ2))
    for band in (0, 1):
        g = F.geometry(hf, band, 120)
        print(f"t3 sign {sign:+d} band {band}: C={g['C']:+.3f} T={g['T']:.4f} gap/width={g['indirect']/g['width']:.1f}", flush=True)

sign, band = int(sys.argv[1]), int(sys.argv[2])
hf = lambda kx, ky: F.h_checker(kx, ky, t3=sign / (2 + 2 * F.SQ2))
for (N1, N2, Np) in ((3, 6, 6), (4, 6, 8)):
    t0 = time.time()
    P = F.Projected(hf, band, N1, N2, F.terms_checker(1.0))
    spec = P.spectrum(Np, nev=4)
    s = F.summarize(spec, N2)
    print(N1, N2, Np, s, f"{time.time()-t0:.0f}s", flush=True)
    for K in sorted(spec):
        print("  ", (K // N2, K % N2), np.round(spec[K][:3], 5))
