"""Small-r asymptotics of the ideality/gap trade-off (two bands, C = 1, range 1).

Ansatz (matched asymptotics): h = (rho Re q, rho Im q, a (p - mu)), rho -> 0,
with p >= 0 a real trig polynomial, p ~ |k|^2/2 at k = 0, q ~ kx + i ky at 0,
and mu = rho^2/(2a) (conformal core). Then

    r -> rho^2 / (2 a^2 P),  P = max p
    T -> rho^2 J / (2 pi a^2),  J = integral over the BZ of |d_z (q/p)|^2
    T / r -> kappa = P * J / pi.

This script evaluates J on a C4-symmetric two-parameter family
    p = (A+1) - A (cos kx + cos ky) - (1-A) cos kx cos ky        (P = 2 for 0<=A<=1/2)
    q = (1-b)(sin kx + i sin ky) + b (sin kx cos ky + i sin ky cos kx)
and minimizes kappa(A, b).
"""
import math
import numpy as np
from scipy.optimize import minimize


def J(A, b, L=1024):
    k = (np.arange(L) + 0.5) * 2 * np.pi / L
    kx, ky = np.meshgrid(k, k, indexing="ij")
    cx, cy, sx, sy = np.cos(kx), np.cos(ky), np.sin(kx), np.sin(ky)
    p = (A + 1) - A * (cx + cy) - (1 - A) * cx * cy
    px = A * sx + (1 - A) * sx * cy
    py = A * sy + (1 - A) * cx * sy
    q = (1 - b) * (sx + 1j * sy) + b * (sx * cy + 1j * sy * cx)
    qx = (1 - b) * cx + b * (cx * cy - 1j * sy * sx)
    qy = (1 - b) * 1j * cy + b * (-sx * sy + 1j * cy * cx)
    dz = lambda fx, fy: 0.5 * (fx - 1j * fy)
    d = (dz(qx, qy) * p - q * dz(px, py)) / p**2
    return (np.abs(d) ** 2).mean() * (2 * np.pi) ** 2, p.max()


if __name__ == "__main__":
    j, P = J(1.0, 0.0)
    print(f"hand family (A=1, b=0): J={j:.5f} P={P:.3f} kappa={P * j / math.pi:.5f}  (direct numerics gave 1.66)")
    best = None
    for A in np.linspace(0, 1, 21):
        for b in np.linspace(-1, 1.5, 26):
            j, P = J(A, b, 384)
            v = P * j / math.pi
            if best is None or v < best[0]:
                best = (v, A, b)
    print("coarse best kappa=%.5f at A=%.3f b=%.3f" % best)
    f = lambda x: (lambda j, P: P * j / math.pi)(*J(x[0], x[1], 768))
    res = minimize(f, best[1:], method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-12))
    A, b = res.x
    for L in (768, 1536, 3072):
        j, P = J(A, b, L)
        print(f"L={L}: A={A:.6f} b={b:.6f} J={j:.8f} P={P:.6f} kappa={P * j / math.pi:.8f}")
    print("compare: 2/3 = %.8f, 2/pi = %.8f" % (2 / 3, 2 / math.pi))
