"""Reduced problem with displaced orbitals (square lattice, range 1).

Same-site:  kappa      = (P/pi) * J,        J = integral |d_z(q/p)|^2  (>= 1 by Cauchy-Schwarz)
Displaced:  kappa_disp = (P/pi) * (J - 1),  the constant "1" (the squared mean of d_z(q/p)) is
            cancelled by tilting the far field and displacing the orbitals.
For fixed p the minimiser q is the same least-squares solution in both cases.
p_A = (A+1) - A (cos x + cos y) - (1-A) cos x cos y,  P = max(2, 4A).
"""
import math
import numpy as np


def Jmin(A, L):
    k = (np.arange(L) + 0.5) * 2 * math.pi / L
    x, y = np.meshgrid(k, k, indexing="ij")
    f, d1, d2 = [np.ones_like(x)], [np.zeros_like(x)], [np.zeros_like(x)]
    for rx in range(-1, 2):
        for ry in range(-1, 2):
            if (rx > 0) or (rx == 0 and ry > 0):
                ph = x * rx + y * ry
                f += [np.cos(ph), np.sin(ph)]
                d1 += [-rx * np.sin(ph), rx * np.cos(ph)]
                d2 += [-ry * np.sin(ph), ry * np.cos(ph)]
    f, d1, d2 = np.array(f), np.array(d1), np.array(d2)
    dz = lambda a, b: (a - 1j * b) / 2
    cx, cy, sx, sy = np.cos(x), np.cos(y), np.sin(x), np.sin(y)
    p = (A + 1) - A * (cx + cy) - (1 - A) * cx * cy
    pz = dz(A * sx + (1 - A) * sx * cy, A * sy + (1 - A) * cx * sy)
    G = (dz(d1, d2) * p - f * pz) / p**2
    M = G.reshape(9, -1).T * (2 * math.pi / L)
    k0 = np.zeros((1, 1))
    f0 = f[:, :1, :1].reshape(9) * 0
    # values of basis and derivatives at k = 0
    f0, g1, g2, j = [1.0], [0.0], [0.0], 0
    for rx in range(-1, 2):
        for ry in range(-1, 2):
            if (rx > 0) or (rx == 0 and ry > 0):
                f0 += [1.0, 0.0]; g1 += [0.0, rx]; g2 += [0.0, ry]
    f0, g1, g2 = np.array(f0, complex), np.array(g1, complex), np.array(g2, complex)
    Cm = np.array([f0, dz(g1, g2), np.conj(dz(g1.real, g2.real))])
    c0 = np.linalg.lstsq(Cm, np.array([0, 1, 0], complex), rcond=None)[0]
    Z = np.linalg.svd(Cm)[2][3:].conj().T
    yv = np.linalg.lstsq(M @ Z, -M @ c0, rcond=None)[0]
    return np.linalg.norm(M @ (c0 + Z @ yv)) ** 2


if __name__ == "__main__":
    print("check A=0.5: J should be 31 pi/96 =", 31 * math.pi / 96)
    for A in (0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0, 1.2, 1.5, 2.0):
        J1, J2 = Jmin(A, 384), Jmin(A, 768)
        J = J2 + (J2 - J1) / 3
        P = max(2.0, 4 * A)
        print(f"A={A:.2f} P={P:.2f} J={J:.8f} J-1={J-1:+.6f} same-site kappa={P/math.pi*J:.6f} displaced kappa={P/math.pi*(J-1):.6f}", flush=True)
