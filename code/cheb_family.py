"""Range-d family with T/r -> 31/(48 d^2).

h = (s_d(w) + eps) * g,  g = Theorem 1 family (range 1, A = 1/2, b = 11/32),
w = cos^2(kx/2) cos^2(ky/2),  c = 2w - 1,  s_d = (1 - T_d(c)) / (d^2 (1 - c)).
s_d is a polynomial of degree d-1 in w, so h has range d. The factor is positive,
so n and T are those of g; (s_d + eps) * p -> (1 - T_d(c))/d^2 has maximum 2/d^2,
which is the Bernstein bound. eps = rho^2 / (2 sin^2(pi/d)) keeps the gap minimum at k = 0.

Usage: python cheb_family.py
"""
import math
import numpy as np
from numpy.polynomial import chebyshev as Ch
from numpy.polynomial import polynomial as Po
import check_proof as cp


def s_poly(d):
    one_minus_T = -Ch.cheb2poly([0] * d + [1]); one_minus_T[0] += 1
    quo, rem = Po.polydiv(one_minus_T, [1, -1])
    assert abs(rem).max() < 1e-12
    return quo / d**2


if __name__ == "__main__":
    for d in (1, 2, 3, 4, 5):
        sp = s_poly(d)
        print(f"d={d}: 31/(48 d^2)={31 / 48 / d**2:.6f}  bound 2/(pi d^2)={2 / math.pi / d**2:.6f}  s_d(c) coeffs={np.round(sp, 5)}")
        for rho in (0.05, 0.025, 0.0125):
            (x, y), dA = cp.grid(3200)
            h, dhx, dhy = cp.family(x, y, rho, rho**2 / 2)
            trg, om, e = cp.excess(h, dhx, dhy)
            C = om.sum() * dA / (2 * math.pi)
            T = trg.sum() * dA / (2 * math.pi) - abs(C)
            c = 2 * np.cos(x / 2) ** 2 * np.cos(y / 2) ** 2 - 1
            eps = 0.0 if d == 1 else rho**2 / (2 * math.sin(math.pi / d) ** 2)
            es = (Po.polyval(c, sp) + eps) * e
            i = np.unravel_index(es.argmin(), es.shape)
            rmin = (1 + eps) * rho**2 / 2          # proven minimum, at k = 0 (the grid misses k = 0)
            r = rmin / es.max()
            print(f"   rho={rho}: C={C:+.3f} r={r:.4e} T/r*d^2={T / r * d * d:.5f} gap minimum at |k|={math.hypot(x[i], y[i]):.4f} "
                  f"grid min/exact min={es.min() / rmin:.4f} max*d^2/2={es.max() * d * d / 2:.5f}", flush=True)
