"""Flux insertion for bosons at nu = 1/2 in the two-orbital family: spectrum against the twist theta_y.

usage: python fci_boson_flux.py N1 N2 Np rho [nsteps]
For each theta in [0, 2] prints the two lowest levels with their momentum sectors and the third level.
A Laughlin pair must stay separated from the rest for all theta and return to itself after the flux period.
"""
import sys
import numpy as np
import numba as nb
import fci_ed as F
import fci_boson as B

nb.set_num_threads(6)
N1, N2, Np, rho = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
ns = int(sys.argv[5]) if len(sys.argv) > 5 else 10
hf = lambda kx, ky: F.h_two(kx, ky, rho)
mingap = 1e9
for i in range(2 * ns + 1):
    th = i / ns
    P = B.Projected(hf, 0, N1, N2, B.onsite_terms(2, 1.0), th=(0.0, th))
    spec = P.spectrum(Np, nev=3)
    lv = sorted((e, K) for K, w in spec.items() for e in w)
    gap = lv[2][0] - lv[1][0]; mingap = min(mingap, gap)
    print(f"theta={th:.2f}: " + " ".join(f"({K//N2},{K%N2}){e:.5f}" for e, K in lv[:4]) + f"  gap={gap:.5f}", flush=True)
print(f"minimum gap over the twist: {mingap:.5f}")
