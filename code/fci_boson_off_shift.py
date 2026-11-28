"""Mesh-shift test for coefficient-file models: python fci_boson_off_shift.py N1 N2 Np file1,file2,..."""
import sys, math
import numpy as np
import numba as nb
import fci_boson as B

nb.set_num_threads(4)
N1, N2, Np = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
SIG = [np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, -1j], [1j, 0]], dtype=complex),
       np.array([[1, 0], [0, -1]], dtype=complex)]
ms = [(m, n) for m in range(-1, 2) for n in range(-1, 2)]
for f in sys.argv[4].split(","):
    Z = np.load(f)
    def hf(kx, ky):
        H = np.zeros((2, 2), dtype=complex)
        for i, (m, n) in enumerate(ms):
            c, s = math.cos(m * kx + n * ky), math.sin(m * kx + n * ky)
            for a in range(3):
                H += (Z[0][a, i] * c + Z[1][a, i] * s) * SIG[a]
        return H
    for th in ((0.0, 0.0), (0.5, 0.5), (0.5, 0.0), (0.0, 0.5), (0.25, 0.25)):
        P = B.Projected(hf, 0, N1, N2, B.onsite_terms(2, 1.0), th=th)
        E0, spread, gap, s = B.report(P.spectrum(Np, nev=3), N2, nshow=3)
        print(f"{f} theta={th}: E0/N={E0/Np:.6f} spread2={spread:.6f} gap={gap:.6f}", flush=True)
