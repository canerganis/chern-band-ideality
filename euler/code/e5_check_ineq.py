"""E5: numerical check of the two finite-dimensional inequalities in Astra's bridge proof
(out_astra_bridge.md, (14) and (15)).

m(z) = (2x, 2y, |z|^2-1)/(1+|z|^2) (BP bubble), z = t u, |t| <= 1, u in S^1,
s(t,u) = ((t^2-1)u - 2t e3)/(1+t^2), Pi_u = u u^T + e3 e3^T.
Measure on the unit disc: |t| dt dtheta/(2 pi) over t in [-1,1] (equals dz/pi).
P: symmetric 3x3, entries polynomials of degree <= k in (x,y), P_33 = 0.

(14) k=2:  sup_{t,u} ||P(tu) Pi_u||  <=  C14 * ||R(P)||_2,  R(P) = (I - m m^T) P m.   Astra: C14 <= 8000
(15) k=3:  ||P(0)||                  <=  C15 * ||S(P)||_2,  S(P) = s^T P m.           Astra: C15 <= 6000

Both sides are linear in P. Best constant = max over test functionals l(P) = y^T P(z) x (unit x, y
in the relevant spaces) of sqrt(l^T G^+ l), G = Gram matrix of the constraint map, after checking
that l vanishes on ker G (otherwise the inequality is false).
"""
import numpy as np, itertools, sys

def monos(k):
    return [(i, j) for d in range(k + 1) for i in range(d + 1) for j in [d - i]]
ENT = [(0, 0), (1, 1), (0, 1), (0, 2), (1, 2)]  # free entries (P33 = 0)

def basis_matrix(k, x, y):
    """returns array (nparam, 3, 3) of P(x,y) for each basis element"""
    out = []
    for (i, j) in monos(k):
        val = x ** i * y ** j
        for (a, b) in ENT:
            M = np.zeros((3, 3)); M[a, b] = val; M[b, a] = val
            out.append(M)
    return np.array(out)

def grid(nt=161, nth=96):
    ts = np.linspace(-1, 1, nt); ths = np.arange(nth) / nth * np.pi  # u and -u: t covers both
    w = []; pts = []
    dt = ts[1] - ts[0]
    for th in ths:
        for t in ts:
            wt = abs(t) * dt * (np.pi / nth) / (2 * np.pi) * 2  # theta over [0,pi) with t in [-1,1]
            pts.append((t, th)); w.append(wt)
    return pts, np.array(w)

def mvec(t, th):
    u = np.array([np.cos(th), np.sin(th), 0.0]); e3 = np.array([0, 0, 1.0])
    m = (2 * t * u + (t * t - 1) * e3) / (1 + t * t)
    s = ((t * t - 1) * u - 2 * t * e3) / (1 + t * t)
    return u, e3, m, s

def check14():
    k = 2; pts, w = grid()
    rows = []
    for (t, th), wt in zip(pts, w):
        u, e3, m, s = mvec(t, th)
        Bm = basis_matrix(k, t * u[0], t * u[1])  # (np,3,3)
        Pm = Bm @ m                                # (np,3)
        Rm = Pm - np.outer(Pm @ m, m)              # (np,3)  R = (I - m m^T) P m
        rows.append(np.sqrt(wt) * Rm.T)            # (3, np)
    A = np.vstack(rows); G = A.T @ A
    ev, V = np.linalg.eigh(G)
    tol = 1e-10 * ev.max()
    ker = V[:, ev < tol]; Gp = (V[:, ev >= tol] / ev[ev >= tol]) @ V[:, ev >= tol].T
    print("C14: kernel dim of R-map:", ker.shape[1])
    best = 0.0; worst_ker = 0.0
    for t in np.linspace(-1, 1, 41):
        for th in np.linspace(0, np.pi, 25):
            u, e3, m, s = mvec(t, th)
            Bm = basis_matrix(k, t * u[0], t * u[1])
            # ||P Pi_u|| = max over unit x in Pi_u, unit y in R^3 of y^T P x
            for phi in np.linspace(0, np.pi, 13):
                x = np.cos(phi) * u + np.sin(phi) * e3
                Px = Bm @ x  # (np,3): l_y(P) = y^T P x, best y: maximise over y -> use dual norm of vector functional
                # dual norm of the vector-valued map P -> P x under constraint ||R(P)||<=1: sqrt(max eig of Px^T G^+ Px)
                L = Px  # (np,3)
                worst_ker = max(worst_ker, np.abs(ker.T @ L).max() if ker.size else 0)
                Mq = L.T @ Gp @ L
                best = max(best, np.sqrt(np.linalg.eigvalsh(Mq).max()))
    print(f"C14 best constant ~ {best:.2f} (Astra bound 8000); max |l on kernel| = {worst_ker:.2e} (must be ~0)")

def check15():
    k = 3; pts, w = grid()
    rows = []
    for (t, th), wt in zip(pts, w):
        u, e3, m, s = mvec(t, th)
        Bm = basis_matrix(k, t * u[0], t * u[1])
        Sm = (Bm @ m) @ s   # (np,)
        rows.append(np.sqrt(wt) * Sm[None, :])
    A = np.vstack(rows); G = A.T @ A
    ev, V = np.linalg.eigh(G)
    tol = 1e-10 * ev.max()
    ker = V[:, ev < tol]; Gp = (V[:, ev >= tol] / ev[ev >= tol]) @ V[:, ev >= tol].T
    B0 = basis_matrix(k, 0.0, 0.0)  # (np,3,3)
    print("C15: kernel dim of S-map:", ker.shape[1])
    # does every kernel element have P(0) = 0 ?
    P0ker = np.einsum('pk,pij->kij', ker, B0) if ker.size else np.zeros((0, 3, 3))
    print("   max |P(0)| over normalised kernel elements:", np.abs(P0ker).max() if ker.size else 0.0)
    best = 0.0
    for a in range(3):
        for b in range(3):
            pass
    # ||P(0)|| = max over unit x, y of y^T P(0) x; dual norm of matrix-valued map P -> P(0)
    L = B0.reshape(B0.shape[0], 9)  # (np, 9)
    Mq = L.T @ Gp @ L               # 9x9: sup over Frobenius-unit functionals; op norm <= Frobenius
    print(f"C15 best constant <= {np.sqrt(np.linalg.eigvalsh(Mq).max()):.2f} (Frobenius-dual bound; Astra bound 6000)")

check14()
check15()
