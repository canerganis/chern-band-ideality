"""Independent check of disp_theory.md (does not import the scripts written with it).

1. Closed form J(A,b) against direct quadrature, and the explicit bound at A=53/81, b=5/16.
2. Lemma 1: integral of d_z(q/p) equals -2 pi.
3. Theorem D: T/r for the tilted displaced family at 90 and 60 degrees, spectral derivatives.

Usage: python verify_disp.py
"""
import math

import numpy as np


def grid(N):
    k = (np.arange(N) + 0.5) * 2 * math.pi / N - math.pi
    return np.meshgrid(k, k, indexing="ij")


def pq(x, y, A, b):
    p = (A + 1) - A * (np.cos(x) + np.cos(y)) - (1 - A) * np.cos(x) * np.cos(y)
    q = (1 - b) * (np.sin(x) + 1j * np.sin(y)) + b * (np.sin(x) * np.cos(y) + 1j * np.sin(y) * np.cos(x))
    return p, q


def a_field(x, y, A, b):
    p, q = pq(x, y, A, b)
    px = A * np.sin(x) + (1 - A) * np.sin(x) * np.cos(y)
    py = A * np.sin(y) + (1 - A) * np.sin(y) * np.cos(x)
    qx = (1 - b) * np.cos(x) + b * (np.cos(x) * np.cos(y) - 1j * np.sin(y) * np.sin(x))
    qy = (1 - b) * 1j * np.cos(y) + b * (-np.sin(x) * np.sin(y) + 1j * np.cos(y) * np.cos(x))
    dzp, dzq = (px - 1j * py) / 2, (qx - 1j * qy) / 2
    return (p * dzq - q * dzp) / p**2


def J_closed(A, b):
    h = math.sqrt(2 * A - 1)
    L = math.atan(h) / h
    d = (2 * A - 1) ** 2
    j0 = ((20 * A**4 - 24 * A**3 + 9 * A**2 - 2 * A + 2) / (12 * A) - 2 * A * (A - 1) ** 2 * L) / d
    j1 = (2 * (4 * A**3 - 7 * A**2 + 3 * A - 1) / (3 * A) - 4 * A * (A - 1) * L) / d
    j2 = (2 * (3 * A**2 - 2 * A + 1) / (3 * A) + 4 * A * (A - 1) * L) / d
    return math.pi * (j0 + j1 * b + j2 * b * b)


def T_family(A, b, rho, theta, lam, N=1536):
    x, y = grid(N)
    p, q = pq(x, y, A, b)
    h0 = np.stack([rho * q.real, rho * q.imag, p - rho**2 / 2])
    c, s = math.cos(theta), math.sin(theta)
    h = np.stack([c * h0[0] + s * h0[2], h0[1], -s * h0[0] + c * h0[2]])
    nh = np.sqrt((h**2).sum(0))
    n = h / nh
    kf = np.fft.fftfreq(N, 1.0 / N)
    dx = np.fft.ifft(1j * kf[None, :, None] * np.fft.fft(n, axis=1), axis=1).real
    dy = np.fft.ifft(1j * kf[None, None, :] * np.fft.fft(n, axis=2), axis=2).real
    zxn = np.stack([-n[1], n[0], np.zeros_like(n[0])])
    out = []
    for sign in (1, -1):
        d = (0.0, sign * lam * rho / (math.pi * s))
        e = ((dx + d[0] * zxn) ** 2).sum(0) + ((dy + d[1] * zxn) ** 2).sum(0)
        out.append(e.mean() * 4 * math.pi**2 / (8 * math.pi) - 1)
    return min(out), nh.min() / nh.max()


if __name__ == "__main__":
    x, y = grid(3072)
    for A, b in ((53 / 81, 5 / 16), (0.6546932706, 0.3113120494), (0.8, 0.2)):
        a = a_field(x, y, A, b)
        w = 4 * math.pi**2
        Jn = (abs(a) ** 2).mean() * w
        P = max(2, 4 * A)
        print(f"A={A:.6f} b={b:.6f}: J quad={Jn:.9f} closed={J_closed(A, b):.9f} "
              f"int a={(a.mean() * w).real:+.6f} (-2pi={-2 * math.pi:.6f}) (P/pi)(J-1)={P / math.pi * (J_closed(A, b) - 1):.9f}")
    A, b = 0.6546932706, 0.3113120494
    for deg in (90, 60):
        for rho in (0.2, 0.1, 0.05):
            T, r = T_family(A, b, rho, math.radians(deg), 1.0)
            T0, _ = T_family(A, b, rho, math.radians(deg), 0.0)
            print(f"theta={deg} rho={rho}: r={r:.3e} T/r displaced={T / r:.4e} same-site={T0 / r:.4f}")
