"""Two-orbital comparator (range 1 family of proof.md), same interaction as fci_three.py.

usage: python fci_two.py geom
       python fci_two.py ed N1 N2 Np U V rho1,rho2,...
"""
import sys, time
import numpy as np
import numba as nb
import fci_ed as F

nb.set_num_threads(6)
if sys.argv[1] == "geom":
    print("rho | C T sigF r")
    for rho in (0.3, 0.5, 0.7, 1.0, 1.4, 2.0, 3.0):
        g = F.geometry(lambda kx, ky: F.h_two(kx, ky, rho), 0, 300)
        print(f"{rho} | {g['C']:+.2f} {g['T']:.4f} {g['sigF']:.2f} {g['gap']/g['Wtot']:.4f}", flush=True)
else:
    N1, N2, Np = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    U, V = float(sys.argv[5]), float(sys.argv[6])
    for rho in [float(x) for x in sys.argv[7].split(",")]:
        t0 = time.time()
        P = F.Projected(lambda kx, ky: F.h_two(kx, ky, rho), 0, N1, N2, F.terms_colocated(2, U, V))
        spec = P.spectrum(Np, nev=3)
        s = F.summarize(spec, N2)
        print(f"TWO N={Np} {N1}x{N2} U={U} V={V} rho={rho}: E0={s['E0']:.5f} spread={s['spread']:.5f} "
              f"gap={s['gap']:.5f} gap/spread={s['gap']/max(s['spread'],1e-12):.1f} sectors={s['sectors']} {time.time()-t0:.0f}s", flush=True)
        lv = sorted((e, K) for K, w in spec.items() for e in w)[:10]
        print("   lowest:", " ".join(f"({K//N2},{K%N2}){e:.4f}" for e, K in lv), flush=True)
