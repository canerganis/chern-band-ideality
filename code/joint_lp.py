"""Joint bound: range-a pair (q, p) with J close to 1, times the best positive multiplier s of
range n (LP), total range d = a + n:   kappa_d <= t_min * J / pi,  t_min = min max(s p), s(0) = 1, s >= 0.
Bernstein: t_min >= 2/d^2. Compare d^2 * t_min * J / pi with 2/pi = 0.63662 and 31/48 = 0.64583.
Check: p0 = 1 - c must give t_min = 2/(n+1)^2 exactly.

Usage: python joint_lp.py
"""
import math
import numpy as np
from scipy.optimize import linprog
from disp_range import p_and_dz, slope


def tmin(p, x, y, n):
    cols = []
    for r in range(n + 1):
        for s in range(r, n + 1):
            f = np.cos(r * x) * np.cos(s * y) + np.cos(s * x) * np.cos(r * y)
            cols.append((f / f.flat[0]).ravel())          # normalised to 1 at k = 0 (grid point 0 is k = 0)
    B = np.array(cols).T
    nb = B.shape[1]
    pv = p.ravel()
    A_ub = np.vstack([np.hstack([B * pv[:, None], -np.ones((len(pv), 1))]), np.hstack([-B, np.zeros((len(pv), 1))])])
    b_ub = np.zeros(2 * len(pv))
    A_eq = np.array([[1.0] * nb + [0.0]])
    res = linprog([0.0] * nb + [1.0], A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0], bounds=[(None, None)] * (nb + 1), method="highs")
    return res.x[-1]


if __name__ == "__main__":
    N = 97
    k = np.linspace(0, math.pi, N)
    x, y = np.meshgrid(k, k, indexing="ij")
    p0 = 2 - (1 + np.cos(x)) * (1 + np.cos(y)) / 2
    for n in (1, 2, 3):
        print(f"check p0, n={n}: t_min={tmin(p0, x, y, n):.6f}  2/(n+1)^2={2 / (n + 1) ** 2:.6f}")
    v = np.load("out_disp_range_d2.npy")
    _, (res, P, _) = slope(v, 2, 384)
    J = 1 + res
    p2, _ = p_and_dz(v, x, y)
    print(f"range-2 pair: J-1={res:.3e} max p={P:.4f}")
    for n in range(0, 7):
        t = tmin(p2, x, y, n) if n > 0 else p2.max()
        d = 2 + n
        print(f"d={d} (a=2, n={n}): t_min={t:.6f} Bernstein 2/d^2={2 / d**2:.6f} ratio={t * d * d / 2:.5f}  d^2*kappa bound={d * d * t * J / math.pi:.5f}")
