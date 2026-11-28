"""Sanity checks for proof_unconditional.md (numerical, CPU, a few seconds).

Family (range 1) whose image comes back into a cap of the sphere far from the
bubble, so that the set X of Lemma 5 is nonempty for the chosen cap:

    f  = (1 - cos kx cos ky)/2            zeros at (0,0) and (pi,pi), Hessian I/2
    g2 = (1 - cos kx)(1 - cos ky)/4       equals 1 at (pi,pi), O(|k|^4) at 0
    q  = sin kx + i sin ky + beta (2 - cos kx - cos ky)/4
    h  = (rho Re q, rho Im q, f - mu - eta g2),  mu = rho^2, eta = s rho^2

q(pi,pi) = beta != 0, so n does not reach -z at (pi,pi) and the degree stays 1,
but n passes through the cap V around p (p on the equator) a second time there.

Checked:
 (1) T computed from grad n equals the integral of e = (2/pi)|d_z v|^2/(1+|v|^2)^2.
 (2) On X = (preimage of V) minus (bubble part): int |d_zbar v|^2 = int |d_z v|^2
     up to grid error (degree zero over the cap), and int over the bubble part of
     (|d_zbar v|^2 - |d_z v|^2) equals pi/W^2 (degree one).
 (3) |int_X d_zbar v| <= |X|^(1/2) (pi/2)^(1/2) (1 + W^-2) T^(1/2).
 (4) T/r against 2/pi.
"""
import math
import sys

import numpy as np


def run(rho, s=1.0, beta=1.0, L=1536, eps=0.4, phi=0.3):
    k = (np.arange(L) + 0.5) * 2 * math.pi / L
    kx, ky = np.meshgrid(k, k, indexing="ij")
    cx, sx, cy, sy = np.cos(kx), np.sin(kx), np.cos(ky), np.sin(ky)
    mu, eta = rho**2, s * rho**2
    h = np.stack([rho * (sx + beta * (2 - cx - cy) / 4), rho * sy,
                  (1 - cx * cy) / 2 - mu - eta * (1 - cx) * (1 - cy) / 4])
    hx = np.stack([rho * (cx + beta * sx / 4), 0 * cx,
                   sx * cy / 2 - eta * sx * (1 - cy) / 4])
    hy = np.stack([rho * (beta * sy / 4), rho * cy,
                   cx * sy / 2 - eta * (1 - cx) * sy / 4])
    a = np.sqrt((h**2).sum(0))
    n = h / a
    nx = (hx - n * (n * hx).sum(0)) / a
    ny = (hy - n * (n * hy).sum(0)) / a
    dA = (2 * math.pi / L) ** 2
    E = 0.5 * ((nx**2).sum(0) + (ny**2).sum(0)).sum() * dA
    deg = (n * np.cross(nx, ny, axis=0)).sum() * dA / (4 * math.pi)
    T = E / (4 * math.pi) - abs(deg)
    r = a.min() / a.max()

    # rotation R1 with R1 p = -z, p = (cos phi, sin phi, 0)
    p = np.array([math.cos(phi), math.sin(phi), 0.0])
    e3 = -p
    e1 = np.array([0.0, 0.0, 1.0])
    e2 = np.cross(e3, e1)
    R = np.stack([e1, e2, e3])            # rows: new axes, R p = -z
    m = np.einsum("ab,bxy->axy", R, n)
    mx = np.einsum("ab,bxy->axy", R, nx)
    my = np.einsum("ab,bxy->axy", R, ny)
    den = 1 - m[2]
    v = (m[0] - 1j * m[1]) / den
    vx = (mx[0] - 1j * mx[1]) / den + (m[0] - 1j * m[1]) * mx[2] / den**2
    vy = (my[0] - 1j * my[1]) / den + (m[0] - 1j * m[1]) * my[2] / den**2
    vz, vzb = (vx - 1j * vy) / 2, (vx + 1j * vy) / 2
    A2, B2 = np.abs(vz) ** 2, np.abs(vzb) ** 2
    exc = [(2 / math.pi) * (Q / (1 + np.abs(v) ** 2) ** 2).sum() * dA for Q in (A2, B2)]
    if exc[0] > exc[1]:                  # orientation: make d_z v the small one
        A2, B2, vzb = B2, A2, vz
        exc = exc[::-1]
    W = 1 / math.tan(eps / 2)
    cap = (n * p[:, None, None]).sum(0) >= math.cos(eps)
    dx = np.minimum(kx, 2 * math.pi - kx)
    dy = np.minimum(ky, 2 * math.pi - ky)
    bub = cap & (dx**2 + dy**2 < 1.0)
    X = cap & ~bub
    areaX = X.sum() * dA
    IzX, IzbX = A2[X].sum() * dA, B2[X].sum() * dA
    lhs = abs(vzb[X].sum() * dA)
    rhs = math.sqrt(areaX) * math.sqrt(math.pi / 2) * (1 + W**-2) * math.sqrt(T)
    degb = (B2[bub].sum() - A2[bub].sum()) * dA / (math.pi / W**2)
    print(f"rho={rho:6.4f} L={L} deg={deg:+.5f} T={T:.5e} T_from_v={exc[0]:.5e} "
          f"r={r:.4e} T/r={T / r:8.3f}")
    print(f"   |X|={areaX:.4f}  int_X|d_z v|^2={IzX:.5e}  int_X|d_zbar v|^2={IzbX:.5e}  "
          f"ratio={IzbX / IzX:.5f}")
    print(f"   |int_X d_zbar v|={lhs:.4e} <= bound {rhs:.4e}   bubble-part degree={degb:.5f}")


if __name__ == "__main__":
    s = float(sys.argv[1]) if len(sys.argv) > 1 else 1.0
    for rho, L in ((0.2, 1024), (0.1, 1536), (0.05, 2048)):
        run(rho, s=s, L=L)
    print("bound 2/pi =", 2 / math.pi)
