"""Reduced problem for the honeycomb lattice (Haldane-type model).

Two sublattices at different positions, nearest-neighbour hopping f(k) and a
sublattice-odd next-nearest term p(k):

    h = (rho Re f, rho Im f, p - mu),   f = sum_i exp(i k.d_i).

Physical (position-aware) convention, so f is not BZ-periodic but |d(f/p)|^2
is. The core must sit at K where f vanishes linearly and conformally. Isotropy
of p at K leaves one parameter t:

    p_t = sum_i (1 - cos phi_i) + t sum_i sin phi_i,  phi_i = (k - K).b_i.

kappa(t) = (a P / (pi l^2)) J(t), a = 9/2, l = 3/2, P = max p_t,
J(t) = integral over the BZ of |d(f/p_t)|^2 with the derivative that kills
the pole. The residue + Cauchy-Schwarz bound of the same-site case does not
apply here because f/p is not periodic.
"""
import math

import numpy as np

D = np.array([[0, 1], [-math.sqrt(3) / 2, -0.5], [math.sqrt(3) / 2, -0.5]])
Bv = np.array([D[1] - D[2], D[2] - D[0], D[0] - D[1]])
A1, A2 = Bv[2], -Bv[0]                                   # Bravais vectors
cr = A1[0] * A2[1] - A1[1] * A2[0]
G1 = 2 * math.pi * np.array([A2[1], -A2[0]]) / cr
G2 = 2 * math.pi * np.array([-A1[1], A1[0]]) / cr
AREA = 4 * math.pi**2 / abs(cr)


def find_K():
    best = None
    for a in np.linspace(0, 1, 7)[:-1]:
        for b in np.linspace(0, 1, 7)[:-1]:
            k = a * G1 + b * G2
            v = abs(np.exp(1j * D @ k).sum())
            if v < 1e-9:
                best = k if best is None else best
    return best


K = find_K()


def J(t, L, which):
    u = (np.arange(L) + 0.5) / L
    a, b = np.meshgrid(u, u, indexing="ij")
    kx, ky = a * G1[0] + b * G2[0], a * G1[1] + b * G2[1]
    e = [np.exp(1j * (kx * d[0] + ky * d[1])) for d in D]
    f = sum(e)
    fx = sum(1j * d[0] * ei for d, ei in zip(D, e))
    fy = sum(1j * d[1] * ei for d, ei in zip(D, e))
    ph = [(kx - K[0]) * bb[0] + (ky - K[1]) * bb[1] for bb in Bv]
    p = sum(1 - np.cos(x) + t * np.sin(x) for x in ph)
    px = sum(bb[0] * (np.sin(x) + t * np.cos(x)) for bb, x in zip(Bv, ph))
    py = sum(bb[1] * (np.sin(x) + t * np.cos(x)) for bb, x in zip(Bv, ph))
    s = -1j if which == "z" else 1j
    dq, dp = (fx + s * fy) / 2, (px + s * py) / 2
    val = np.abs((dq * p - f * dp) / p**2) ** 2
    return val.mean() * AREA, p.max(), p.min()


if __name__ == "__main__":
    print("K =", K, " BZ area =", AREA)
    for which in ("z", "zbar"):
        print("derivative d_" + which)
        for t in (-0.6, -0.4, -0.2, 0.0, 0.2, 0.4, 0.6):
            vals = [J(t, L, which) for L in (200, 400, 800)]
            Js = [v[0] for v in vals]
            print(f"  t={t:+.2f} J={Js[0]:.6f} {Js[1]:.6f} {Js[2]:.6f}  P={vals[2][1]:.4f} min p={vals[2][2]:.2e}"
                  f"  kappa={4.5 * vals[2][1] / (math.pi * 2.25) * Js[2]:.6f}", flush=True)
