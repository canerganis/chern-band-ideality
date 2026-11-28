"""Many-body check of the middle band of the three-orbital model (three_band.md, H + m).

usage: python fci_three.py geom
       python fci_three.py ed N1 N2 Np U V disp rho1,rho2,... [mu kappa]
Fermions at nu = 1/3 in the projected middle band. Interaction: U sum_{a<b} n_a n_b on site
plus V n_i n_j on nearest-neighbour sites. disp = 0: flat-band limit; disp = x: add x * E(k).
"""
import sys, time
import numpy as np
import numba as nb
import fci_ed as F

nb.set_num_threads(6)
mode = sys.argv[1]
if mode == "geom":
    print("mu kappa rho | C T sigF gap indirect width gap/Wtot")
    for (mu, kappa) in ((0.3, 4.0), (0.5, 3.0), (1.0, 2.0), (0.5, 6.0)):
        for rho in (0.1, 0.2, 0.3, 0.5, 0.7, 1.0, 1.4, 2.0):
            hf = lambda kx, ky: F.h_three(kx, ky, rho, mu, kappa)
            g = F.geometry(hf, 1, 300)
            print(f"{mu} {kappa} {rho} | {g['C']:+.2f} {g['T']:.4f} {g['sigF']:.2f} {g['gap']:.3f} "
                  f"{g['indirect']:.3f} {g['width']:.4f} {g['gap']/g['Wtot']:.4f}", flush=True)
else:
    N1, N2, Np = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    U, V, disp = float(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7])
    rhos = [float(x) for x in sys.argv[8].split(",")]
    mu = float(sys.argv[9]) if len(sys.argv) > 9 else 0.3
    kappa = float(sys.argv[10]) if len(sys.argv) > 10 else 4.0
    for rho in rhos:
        t0 = time.time()
        hf = lambda kx, ky: F.h_three(kx, ky, rho, mu, kappa)
        P = F.Projected(hf, 1, N1, N2, F.terms_colocated(3, U, V), disp=disp)
        spec = P.spectrum(Np, nev=3)
        s = F.summarize(spec, N2)
        print(f"N={Np} {N1}x{N2} U={U} V={V} disp={disp} mu={mu} kappa={kappa} rho={rho}: "
              f"E0={s['E0']:.5f} spread={s['spread']:.5f} gap={s['gap']:.5f} "
              f"gap/spread={s['gap']/max(s['spread'],1e-12):.1f} sectors={s['sectors']} {time.time()-t0:.0f}s", flush=True)
        lv = sorted((e, K) for K, w in spec.items() for e in w)[:10]
        print("   lowest:", " ".join(f"({K//N2},{K%N2}){e:.4f}" for e, K in lv), flush=True)
