"""Independent remeasurement of stored displaced-orbital optima (out_twoband_disp_d*_rho*.npy).
n is built from the coefficients on a fresh grid, derivatives by FFT (not the analytic ones
used in the optimiser), delta eliminated by Lemma 0. Reports T at several grids.

Usage: python verify_disp2.py file.npy d
"""
import math
import sys
import numpy as np


def field(theta, d, N):
    k = np.arange(N) * 2 * math.pi / N
    x, y = np.meshgrid(k, k, indexing="ij")
    fs = [np.ones_like(x)]
    for rx in range(-d, d + 1):
        for ry in range(-d, d + 1):
            if (rx > 0) or (rx == 0 and ry > 0):
                ph = x * rx + y * ry
                fs += [np.cos(ph), np.sin(ph)]
    c = theta.reshape(3, len(fs))
    return np.tensordot(c, np.array(fs), axes=1)


def measure(theta, d, N):
    h = field(theta, d, N)
    a = np.sqrt((h**2).sum(0))
    n = h / a
    kf = np.fft.fftfreq(N, 1.0 / N)
    dx = np.fft.ifft(1j * kf[None, :, None] * np.fft.fft(n, axis=1), axis=1).real
    dy = np.fft.ifft(1j * kf[None, None, :] * np.fft.fft(n, axis=2), axis=2).real
    c = math.pi / 2
    E0 = c * ((dx**2).sum(0) + (dy**2).sum(0)).mean()
    jx = (n[0] * dx[1] - n[1] * dx[0]).mean(); jy = (n[0] * dy[1] - n[1] * dy[0]).mean()
    m = (n[0]**2 + n[1]**2).mean()
    deg = 2 * c * (n * np.cross(dx, dy, axis=0)).sum(0).mean()
    return E0 - c * (jx**2 + jy**2) / m - abs(deg), E0 - abs(deg), deg, a.min() / a.max(), (-jx / m, -jy / m)


if __name__ == "__main__":
    theta = np.load(sys.argv[1]); d = int(sys.argv[2])
    for N in (512, 1024, 2048):
        T, T0, deg, r, dl = measure(theta, d, N)
        print(f"N={N}: deg={deg:+.8f} r={r:.6f} T={T:.6e} T/r={T / r:.6e} same-site T={T0:.5f} delta=({dl[0]:+.5f},{dl[1]:+.5f})")
