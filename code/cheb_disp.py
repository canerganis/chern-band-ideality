"""Range 2 by a positive multiplier: h = s * g_A, s = 1 + al (cx + cy - 2) + be (cx cy - 1) >= 0.

n and T are those of the range-1 pair (p_A, q_b); r changes by M(A) = min over s of max(s p_A).
Slopes: same site M J_min / pi, displaced M (J_min - 1) / pi.

Usage: python cheb_disp.py
"""
import math
import numpy as np
from scipy.optimize import linprog
from verify_disp import J_closed

c = np.cos(np.linspace(0, math.pi, 121))
CX, CY = [a.ravel() for a in np.meshgrid(c, c, indexing="ij")]


def Jmin(A):
    f = lambda b: J_closed(A, b)
    j0, jp, jm = f(0.0), f(1.0), f(-1.0)
    j2 = (jp + jm - 2 * j0) / 2; j1 = (jp - jm) / 2
    return j0 - j1 * j1 / (4 * j2)


def M(A):
    p = (A + 1) - A * (CX + CY) - (1 - A) * CX * CY
    a1, a2 = CX + CY - 2, CX * CY - 1
    # variables (al, be, t): minimise t s.t. s p <= t, s >= 0
    Aub = np.vstack([np.column_stack([a1 * p, a2 * p, -np.ones_like(p)]), np.column_stack([-a1, -a2, np.zeros_like(p)])])
    bub = np.concatenate([-p, np.ones_like(p)])
    res = linprog([0, 0, 1], A_ub=Aub, b_ub=bub, bounds=[(None, None)] * 3)
    return res.x[2], res.x[0], res.x[1]


if __name__ == "__main__":
    best = None
    for A in (0.5001, 0.52, 0.55, 0.6, 0.63, 0.65, 0.6547, 0.66, 0.68, 0.7, 0.75, 0.8, 1.0):
        m, al, be = M(A)
        J = Jmin(A)
        print(f"A={A:.4f} M={m:.5f} (al={al:+.4f}, be={be:+.4f}) J_min={J:.6f} same-site={m * J / math.pi:.6f} displaced={m * (J - 1) / math.pi:.3e}")
    print("references: 31/192 =", 31 / 192, " range-1 displaced 9.727e-4")
