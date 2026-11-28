"""Numerical checks for proof_general.md (CPU, about a minute).

A. Two Morse zeros with cancelling residues, range 1.
   f = (1 - cos kx cos ky)/2 has zeros at (0,0) and (pi,pi), both with Hessian (1/2) I.
   q = sin kx + i sin ky is conformal at both, d_z q = +1 and -1, so the residues
   of q/f are +4 and -4 and cancel in the Stokes sum.
   Sequence: h = (rho q, f - mu + c g), g = (2 - cos kx - cos ky)/4, g(0)=0, g(pi,pi)=1.
   The bubble sits at (0,0); c > 0 lifts the second zero.
   Claim checked (Proposition D): T/rho^2 ~ 1/(3 a1 c') as c -> 0, with
   a1 = 1/2 - c/4 and c' = c - mu, so T/r blows up; nothing drops below 2/pi.
B. Range 2 product family h = (S + eps) * g, S = cos^2(kx/2) cos^2(ky/2), g the
   explicit range 1 family of proof.md.  The limit f = S p has two zero circles
   and one Morse zero.  Same n as g, so same T; predicted T/r -> 31/192.
"""
import math

import numpy as np

from check_proof import excess, grid


def two_zero(rho, c, L=1800):
    (x, y), dA = grid(L)
    cx, cy, sx, sy = np.cos(x), np.cos(y), np.sin(x), np.sin(y)
    a0 = 0.5 + c / 4
    mu = rho**2 / (2 * a0)
    f = 0.5 * (1 - cx * cy) - mu + c * (2 - cx - cy) / 4
    fx = 0.5 * sx * cy + c * sx / 4
    fy = 0.5 * cx * sy + c * sy / 4
    h = np.array([rho * sx, rho * sy, f])
    dhx = np.array([rho * cx, 0 * x, fx])
    dhy = np.array([0 * x, rho * cy, fy])
    trg, om, e = excess(h, dhx, dhy)
    C = om.sum() * dA / (2 * math.pi)
    T = trg.sum() * dA / (2 * math.pi) - abs(C)
    emin = min(e.min(), mu, c - mu)          # exact values at the two zeros of q
    return C, T, emin / e.max(), mu


def product(rho, L=2400):
    (x, y), dA = grid(L)
    b = 11 / 32
    cx, cy, sx, sy = np.cos(x), np.cos(y), np.sin(x), np.sin(y)
    mu = rho**2 / 2
    p = 1.5 - (cx + cy) / 2 - cx * cy / 2
    px, py = sx / 2 + sx * cy / 2, sy / 2 + cx * sy / 2
    q1, q2 = sx * (1 - b + b * cy), sy * (1 - b + b * cx)
    g = np.array([rho * q1, rho * q2, p - mu])
    gx = np.array([rho * cx * (1 - b + b * cy), -rho * b * sy * sx, px])
    gy = np.array([-rho * b * sx * sy, rho * cy * (1 - b + b * cx), py])
    trg, om, e = excess(g, gx, gy)
    C = om.sum() * dA / (2 * math.pi)
    T = trg.sum() * dA / (2 * math.pi) - abs(C)
    S = np.cos(x / 2) ** 2 * np.cos(y / 2) ** 2 + rho**2
    a = S * e
    amin = min(a.min(), (1 + rho**2) * mu)   # exact value at k = 0
    return C, T, amin / a.max(), e.min() / e.max()


if __name__ == "__main__":
    print("A. two Morse zeros, cancelling residues (range 1). 2/pi = %.5f" % (2 / math.pi))
    print("   rho     c      C        T/rho^2   1/(3 a1 c')   T/r")
    for rho in (0.1, 0.05, 0.025):
        for c in (0.8, 0.4, 0.2, 0.1, 0.05):
            if c < 8 * rho**2:
                continue
            C, T, r, mu = two_zero(rho, c)
            pred = 1 / (3 * (0.5 - c / 4) * (c - mu))
            print(f"  {rho:6.3f} {c:5.2f} {C:+.4f} {T / rho**2:10.4f} {pred:10.4f} {T / r:10.4f}", flush=True)
    print("B. range 2 product family, limit f has two zero circles. 31/192 = %.5f, 2/(4 pi) = %.5f"
          % (31 / 192, 1 / (2 * math.pi)))
    for rho in (0.2, 0.1, 0.05):
        C, T, r, rg = product(rho)
        print(f"  rho={rho:5.2f} C={C:+.4f} T/r(product)={T / r:.5f} T/r(range 1 factor)={T / rg:.5f}", flush=True)
