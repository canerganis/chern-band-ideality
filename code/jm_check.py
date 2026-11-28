"""Direct check of the range-m families behind jm_range.py: T/rho^2 -> J_m/(2 pi) for
h = (rho q_m, p - rho^2/2), q_m the least-squares optimum of range m (no multiplier needed:
a positive multiplier does not change n or T).

Usage: python jm_check.py
"""
import math
import numpy as np
from jm_range import gram


def coeffs(m, L=768):
    M, C = gram(m, L)
    X = np.linalg.solve(M, C.conj().T)
    lam = np.linalg.solve(C @ X, np.array([1, 0], complex))
    a = X @ lam
    modes = [(r, s) for r in range(-m, m + 1) for s in range(-m, m + 1) if (r > 0) or (r == 0 and s > 0)]
    return modes, a, float((a.conj() @ M @ a).real)


def T_of(modes, a, rho, N):
    k = np.arange(N) * 2 * math.pi / N
    x, y = np.meshgrid(k, k, indexing="ij")
    q = sum(c * np.sin(r * x + s * y) for (r, s), c in zip(modes, a))
    p = 2 - (1 + np.cos(x)) * (1 + np.cos(y)) / 2
    h = np.stack([rho * q.real, rho * q.imag, p - rho**2 / 2])
    nh = np.sqrt((h**2).sum(0))
    n = h / nh
    kf = np.fft.fftfreq(N, 1.0 / N)
    dx = np.fft.ifft(1j * kf[None, :, None] * np.fft.fft(n, axis=1), axis=1).real
    dy = np.fft.ifft(1j * kf[None, None, :] * np.fft.fft(n, axis=2), axis=2).real
    E = ((dx**2).sum(0) + (dy**2).sum(0)).mean() * math.pi / 2
    deg = (n * np.cross(dx, dy, axis=0)).sum(0).mean() * math.pi
    return E - abs(deg), deg, nh.min(), nh.max()


if __name__ == "__main__":
    for m in (1, 2, 3):
        modes, a, J = coeffs(m)
        print(f"m={m}: J={J:.6f} J/2pi={J / (2 * math.pi):.6f}  largest |a|={abs(a).max():.4f}")
        for rho, N in ((0.2, 1024), (0.1, 1536), (0.05, 2560)):
            T, deg, mn, mx = T_of(modes, a, rho, N)
            print(f"   rho={rho}: deg={deg:+.5f} T/rho^2={T / rho**2:.6f}  min|h|/(rho^2/2)={mn / (rho**2 / 2):.5f} max|h|={mx:.4f}")
