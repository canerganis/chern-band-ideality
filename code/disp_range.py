"""Reduced displaced-orbital problem at range d = 1, 2:
    slope(q, p) = (max p / pi) * (J(q, p) - 1),   J - 1 = integral |d_z(q/p) + 1/(2 pi)|^2
(the mean of d_z(q/p) is exactly -1/(2 pi)). q: odd, range d, d_z q(0) = 1, d_zbar q(0) = 0,
least squares. p: even, C4 symmetric, range d, p(0) = 0, Hess p(0) = I, p > 0 elsewhere.
d = 1 must reproduce kappa_disp = 0.000972705 at A = 0.654693.

Usage: python disp_range.py
"""
import math
import numpy as np
from scipy.optimize import minimize


def setup(L):
    k = (np.arange(L) + 0.5) * 2 * math.pi / L - math.pi
    return np.meshgrid(k, k, indexing="ij")


def p_and_dz(v, x, y):
    a2, a3, a4, a5 = v
    a1 = 1 - a2 - 4 * a3 - 5 * a4 - 4 * a5
    a0 = 2 * a1 + a2 + 2 * a3 + 2 * a4 + a5
    cx, cy, sx, sy = np.cos(x), np.cos(y), np.sin(x), np.sin(y)
    c2x, c2y, s2x, s2y = np.cos(2 * x), np.cos(2 * y), np.sin(2 * x), np.sin(2 * y)
    p = a0 - a1 * (cx + cy) - a2 * cx * cy - a3 * (c2x + c2y) - a4 * (cx * c2y + c2x * cy) - a5 * c2x * c2y
    px = a1 * sx + a2 * sx * cy + 2 * a3 * s2x + a4 * (sx * c2y + 2 * s2x * cy) + 2 * a5 * s2x * c2y
    py = a1 * sy + a2 * cx * sy + 2 * a3 * s2y + a4 * (2 * cx * s2y + c2x * sy) + 2 * a5 * c2x * s2y
    return p, (px - 1j * py) / 2


def slope(v, d, L, grid=None):
    x, y = grid if grid is not None else setup(L)
    p, pz = p_and_dz(v, x, y)
    if p.min() <= 1e-9:
        return 1e3, None
    modes = [(r, s) for r in range(-d, d + 1) for s in range(-d, d + 1) if (r > 0) or (r == 0 and s > 0)]
    G = np.array([((r - 1j * s) / 2 * np.cos(r * x + s * y) * p - np.sin(r * x + s * y) * pz) / p**2 for r, s in modes])
    G = G.reshape(len(modes), -1).T
    w = (2 * math.pi / L) ** 2
    t = -np.ones(G.shape[0], complex) / (2 * math.pi)
    C = np.array([[(r - 1j * s) / 2 for r, s in modes], [(r + 1j * s) / 2 for r, s in modes]])
    M = G.conj().T @ G * w
    g = G.conj().T @ t * w
    n = len(modes)
    K = np.block([[M, C.conj().T], [C, np.zeros((2, 2))]])
    sol = np.linalg.solve(K, np.concatenate([g, [1, 0]]))
    a = sol[:n]
    res = float((np.abs(G @ a - t) ** 2).sum() * w)
    return p.max() / math.pi * res, (res, p.max(), a)


if __name__ == "__main__":
    for L in (256, 512):
        s, (res, P, _) = slope([1 - 0.6546932706, 0, 0, 0], 1, L)
        print(f"d=1 check L={L}: A=0.654693 J-1={res:.8f} P={P:.5f} slope={s:.9f} (expect 0.000972705)")
    g = setup(192)
    best = None
    rng = np.random.default_rng(1)
    starts = [[0.35, 0, 0, 0], [0.3, 0.02, 0, 0], [0.2, 0.03, 0.02, 0.0], [0.4, -0.02, 0.01, 0.01]] + [list(rng.normal(0, 0.08, 4) + [0.3, 0, 0, 0]) for _ in range(6)]
    for v0 in starts:
        r = minimize(lambda v: slope(v, 2, 192, g)[0], v0, method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-13, maxiter=4000))
        print(f"start {np.round(v0, 3)} -> slope={r.fun:.4e} v={np.round(r.x, 5)}", flush=True)
        if best is None or r.fun < best.fun:
            best = r
    for L in (256, 512, 768):
        s, (res, P, a) = slope(best.x, 2, L)
        print(f"d=2 best, L={L}: J-1={res:.4e} P={P:.5f} slope={s:.4e}")
    print("v =", best.x)
    np.save("out_disp_range_d2.npy", best.x)
