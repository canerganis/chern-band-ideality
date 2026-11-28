"""Is the range-2 Chebyshev family optimal? Seed the free range-2 optimiser of twoband.py
from h = (w + rho^2) * g_rho and see whether T/r drops below 31/192.

Usage: python cheb_opt.py [L]
"""
import math
import sys

import numpy as np
import torch

import check_proof as cp
import twoband as tb

L = int(sys.argv[1]) if len(sys.argv) > 1 else 512
B, B2 = tb.basis(2, L), tb.basis(2, 2 * L)
k = np.arange(L) * 2 * math.pi / L
x, y = np.meshgrid(k, k, indexing="ij")
F = B[0].numpy().reshape(B[0].shape[0], -1).T
print("31/192 =", 31 / 192, flush=True)
for rho in (0.14, 0.1, 0.07):
    h, _, _ = cp.family(x, y, rho, rho**2 / 2)
    h = (np.cos(x / 2) ** 2 * np.cos(y / 2) ** 2 + rho**2) * h
    c, res, _, _ = np.linalg.lstsq(F, h.reshape(3, -1).T, rcond=None)
    theta = c.T.ravel()
    with torch.no_grad():
        E, deg, rs, r = [float(v) for v in tb.measure(torch.tensor(theta), B2)]
    print(f"rho={rho} seed: fit residual={float(np.abs(F @ c - h.reshape(3, -1).T).max()):.1e} deg={deg:+.4f} r={r:.5f} rs={rs:.5f} T/r={(E - 1) / r:.6f}", flush=True)
    xo = tb.solve(theta, rs, B)
    with torch.no_grad():
        E, deg, rs2, r2 = [float(v) for v in tb.measure(torch.tensor(xo), B2)]
    print(f"rho={rho} optimised: deg={deg:+.4f} r={r2:.5f} rs={rs2:.5f} T={E - 1:.6e} T/r={(E - 1) / r2:.6f}", flush=True)
    np.save(f"out_cheb_opt_rho{rho}.npy", xo)
