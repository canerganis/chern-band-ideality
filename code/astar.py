"""a*(S): the largest isotropic Hessian a of a real function f with Fourier support in the
hopping set S, 0 <= f <= 1, f(0) = 0, Hess f(0) = a I. Linear program on a k grid.
General-lattice lower bound: liminf T/r >= 4 pi / (A_BZ a*(S)),  A_BZ = (2 pi)^2 / A_cell.
Square box |rx|,|ry| <= d must give a* = d^2/2.

Usage: python astar.py
"""
import math
import numpy as np
from scipy.optimize import linprog


def astar(a1, a2, S, N=60):
    a1, a2 = np.array(a1, float), np.array(a2, float)
    cell = abs(a1[0] * a2[1] - a1[1] * a2[0])
    half = [R for R in S if (R[0] > 0) or (R[0] == 0 and R[1] > 0)]
    u = np.arange(N) / N * 2 * math.pi
    U, V = np.meshgrid(u, u, indexing="ij")               # phases k.a1, k.a2
    cols, hess = [np.ones(N * N)], [np.zeros(3)]
    for m, n in half:
        ph = (m * U + n * V).ravel()
        Rv = m * a1 + n * a2
        cols += [np.cos(ph), np.sin(ph)]
        hess += [-np.array([Rv[0] ** 2, Rv[1] ** 2, Rv[0] * Rv[1]]), np.zeros(3)]
    B = np.array(cols).T; H = np.array(hess).T            # H @ c = (f_xx, f_yy, f_xy) at 0
    nb = B.shape[1]
    grad = [np.zeros(2)]
    for m, n in half:
        Rv = m * a1 + n * a2
        grad += [np.zeros(2), Rv]
    Gm = np.array(grad).T
    # variables: c (nb), a.  maximise a
    A_ub = np.vstack([np.hstack([B, np.zeros((N * N, 1))]), np.hstack([-B, np.zeros((N * N, 1))])])
    b_ub = np.concatenate([np.ones(N * N), np.zeros(N * N)])
    A_eq = np.vstack([np.hstack([B[:1], [[0.0]]]),
                      np.hstack([Gm, np.zeros((2, 1))]),
                      np.hstack([H[0:1], [[-1.0]]]), np.hstack([H[1:2], [[-1.0]]]), np.hstack([H[2:3], [[0.0]]])])
    res = linprog([0.0] * nb + [-1.0], A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.zeros(6), bounds=[(None, None)] * (nb + 1), method="highs")
    a = res.x[-1]
    return a, 4 * math.pi / ((2 * math.pi) ** 2 / cell * a)


if __name__ == "__main__":
    sq = ((1, 0), (0, 1)); tri = ((1, 0), (0.5, math.sqrt(3) / 2))
    box = lambda d: [(m, n) for m in range(-d, d + 1) for n in range(-d, d + 1) if (m, n) != (0, 0)]
    dia = lambda d: [(m, n) for m in range(-d, d + 1) for n in range(-d, d + 1) if 0 < abs(m) + abs(n) <= d]
    euc = lambda R2: [(m, n) for m in range(-4, 5) for n in range(-4, 5) if 0 < m * m + n * n <= R2]
    tri_shell = lambda R2: [(m, n) for m in range(-4, 5) for n in range(-4, 5) if 0 < m * m + n * n + m * n <= R2 + 1e-9]
    rows = [("square box d=1", sq, box(1)), ("square box d=2", sq, box(2)), ("square box d=3", sq, box(3)),
            ("square NN only", sq, dia(1)), ("square |m|+|n|<=2", sq, dia(2)), ("square |m|+|n|<=3", sq, dia(3)),
            ("square |R|^2<=4", sq, euc(4)), ("square |R|^2<=5", sq, euc(5)),
            ("triangular NN", tri, tri_shell(1)), ("triangular |R|^2<=3", tri, tri_shell(3)), ("triangular |R|^2<=4", tri, tri_shell(4))]
    for name, (a1, a2), S in rows:
        a, kap = astar(a1, a2, S)
        print(f"{name:22s} |S|={len(S):3d}  a*={a:.5f}  lower bound 4pi/(A_BZ a*)={kap:.5f}")
