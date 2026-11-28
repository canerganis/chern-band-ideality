"""Controls for fci_boson_run.py.

usage: python fci_boson_ctrl.py checker N1 N2 Np      (code validation: checkerboard bosons, on-site U, nu = 1/2)
       python fci_boson_ctrl.py trivial N1 N2 Np rho1,rho2,...
          (two-orbital family with mu = -rho^2/2: same hopping, p - mu > 0 everywhere, Chern number 0)
"""
import sys, time
import numpy as np
import numba as nb
import fci_ed as F
import fci_boson as B

nb.set_num_threads(6)
mode, N1, N2, Np = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
if mode == "checker":
    hf = lambda kx, ky: F.h_checker(kx, ky, t3=-1 / (2 + 2 * F.SQ2))
    g = F.geometry(hf, 1, 160)
    P = B.Projected(hf, 1, N1, N2, [(0, 0, (0, 0), 0.5), (1, 1, (0, 0), 0.5)])
    E0, spread, gap, s = B.report(P.spectrum(Np, nev=3), N2)
    print(f"checkerboard bosons {N1}x{N2} N={Np}: C={g['C']:+.2f} T={g['T']:.4f} sigmaF={g['sigF']:.3f} | E0={E0:.6f} "
          f"spread2={spread:.6f} gap={gap:.6f} ratio={gap/max(spread,1e-12):.2f}", flush=True)
    print("   lowest:", s, flush=True)
else:
    for p in sys.argv[5].split(","):
        rho = float(p); t0 = time.time()
        hf = lambda kx, ky: F.h_two(kx, ky, rho, mu=-rho ** 2 / 2)
        g = F.geometry(hf, 0, 200)
        P = B.Projected(hf, 0, N1, N2, B.onsite_terms(2, 1.0))
        E0, spread, gap, s = B.report(P.spectrum(Np, nev=3), N2)
        print(f"trivial rho={rho} {N1}x{N2} N={Np}: C={g['C']:+.2f} trg-int/2pi={g['T']+abs(g['C']):.4f} | E0={E0:.6f} "
              f"spread2={spread:.6f} gap={gap:.6f} ratio={gap/max(spread,1e-12):.2f} {time.time()-t0:.0f}s", flush=True)
        print("   lowest:", s, flush=True)
