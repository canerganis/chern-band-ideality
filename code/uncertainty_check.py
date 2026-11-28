"""T * (1 + sigma_F^2) along the two-band range 1 family (proof.md Theorem 1) and the three-band family.

1 + sigma_F^2 = <F^2>/<F>^2 = int F^2 d^2k for |C| = 1 (F = Berry curvature, int F = 2 pi).
Claim checked: liminf_{T -> 0} T * int F^2 >= 2/3 (free bubble: T = s^2/(2 pi), int F^2 = 4 pi/(3 s^2)).
"""
import math
import numpy as np
import check_proof as cp

print("two-band family: rho  T  intF2  product  (2/3 = 0.6667, 2/3 * 31 pi/96 = 0.6763)")
for rho in (1.4, 1.0, 0.7, 0.5, 0.3, 0.2, 0.1, 0.05):
    L = int(min(4000, max(600, 40 / rho)))
    (x, y), dA = cp.grid(L)
    trg, om, e = cp.excess(*cp.family(x, y, rho, rho ** 2 / 2))
    C = om.sum() * dA / (2 * math.pi)
    T = trg.sum() * dA / (2 * math.pi) - abs(C)
    F2 = (om ** 2).sum() * dA
    print(f"{rho:5.2f} C={C:+.3f} T={T:.5e} intF2={F2:.4f} product={T * F2:.4f} r={e.min() / e.max():.4f}", flush=True)
