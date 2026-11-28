"""Direct check of the range-2 displaced family from disp_range.py:
h = tilt_90(rho q, p - rho^2/2), delta from Lemma 0. Reports T, r, T/r, T/rho^2, T/rho^4.

Usage: python disp_range_check.py
"""
import math
import numpy as np
from disp_range import slope, p_and_dz

v = np.load("out_disp_range_d2.npy")
s, (res, P, a) = slope(v, 2, 512)
print(f"reduced: J-1={res:.4e} P={P:.5f} slope={s:.4e}  (J-1)/(2 pi)={res / (2 * math.pi):.3e}")
modes = [(r, t) for r in range(-2, 3) for t in range(-2, 3) if (r > 0) or (r == 0 and t > 0)]
for rho, N in ((0.4, 512), (0.2, 768), (0.1, 1536), (0.05, 3072)):
    k = np.arange(N) * 2 * math.pi / N
    x, y = np.meshgrid(k, k, indexing="ij")
    p, _ = p_and_dz(v, x, y)
    q = sum(c * np.sin(r * x + t * y) for (r, t), c in zip(modes, a))
    h = np.stack([p - rho**2 / 2, rho * q.imag, -rho * q.real])
    nh = np.sqrt((h**2).sum(0)); n = h / nh
    kf = np.fft.fftfreq(N, 1.0 / N)
    dx = np.fft.ifft(1j * kf[None, :, None] * np.fft.fft(n, axis=1), axis=1).real
    dy = np.fft.ifft(1j * kf[None, None, :] * np.fft.fft(n, axis=2), axis=2).real
    c = math.pi / 2
    E0 = c * ((dx**2).sum(0) + (dy**2).sum(0)).mean()
    jx = (n[0] * dx[1] - n[1] * dx[0]).mean(); jy = (n[0] * dy[1] - n[1] * dy[0]).mean()
    m = (n[0]**2 + n[1]**2).mean()
    deg = 2 * c * (n * np.cross(dx, dy, axis=0)).sum(0).mean()
    T = E0 - c * (jx**2 + jy**2) / m - abs(deg)
    r = nh.min() / nh.max()
    print(f"rho={rho}: deg={deg:+.6f} r={r:.5f} T={T:.4e} T/r={T / r:.4e} T/rho^2={T / rho**2:.4e} T/rho^4={T / rho**4:.4e} "
          f"same-site T/r={(E0 - abs(deg)) / r:.4f} delta=({-jx / m:+.4f},{-jy / m:+.4f})")
