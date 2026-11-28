"""Checkerboard model (Sun, Gu, Katsura, Das Sarma 2011) against the displaced-orbital law.

Sites A at (0,0), B at (1/2,1/2); in the physical embedding
    h = (4 t1 cos(phi) cos(kx/2) cos(ky/2), 4 t1 sin(phi) sin(kx/2) sin(ky/2), 2 t2 (cos kx - cos ky)).
T uses the metric of this embedding; t3 only enters the identity part and does not change n.
Also reported: T at the best extra shift of the orbitals (Lemma 0) and T in the same-site gauge.

Usage: python checkerboard.py
"""
import math
import numpy as np

N = 2048
k = np.arange(N) * 4 * math.pi / N          # [0, 4 pi): n is 4 pi periodic
x, y = np.meshgrid(k, k, indexing="ij")
kf = np.fft.fftfreq(N, 1.0 / N) * 0.5       # derivative wavenumbers on a 4 pi box


def report(t1, t2, phi, label):
    h = np.stack([4 * t1 * math.cos(phi) * np.cos(x / 2) * np.cos(y / 2),
                  4 * t1 * math.sin(phi) * np.sin(x / 2) * np.sin(y / 2),
                  2 * t2 * (np.cos(x) - np.cos(y))])
    a = np.sqrt((h**2).sum(0))
    n = h / a
    dx = np.fft.ifft(1j * kf[None, :, None] * np.fft.fft(n, axis=1), axis=1).real
    dy = np.fft.ifft(1j * kf[None, None, :] * np.fft.fft(n, axis=2), axis=2).real
    c = 4 * math.pi**2 / (8 * math.pi)
    E = c * ((dx**2).sum(0) + (dy**2).sum(0)).mean()
    deg = c * 2 * (n * np.cross(dx, dy, axis=0)).sum(0).mean() / 1.0
    jx = (n[0] * dx[1] - n[1] * dx[0]).mean(); jy = (n[0] * dy[1] - n[1] * dy[0]).mean()
    m = (n[0]**2 + n[1]**2).mean()
    Ebest = E - c * (jx**2 + jy**2) / m
    # same-site gauge: delta = -(1/2,1/2) relative to the physical embedding
    d = (-0.5, -0.5)
    Esame = E + c * (2 * (d[0] * jx + d[1] * jy) + (d[0]**2 + d[1]**2) * m)
    r = a.min() / a.max()
    print(f"{label}: C={deg:+.4f} r={r:.4f} T_phys={E - abs(deg):.5f} T/r={(E - abs(deg)) / r:.4f} "
          f"extra shift=({-jx / m:+.4f},{-jy / m:+.4f}) T_best={Ebest - abs(deg):.5f} T_same-site={Esame - abs(deg):.5f}")
    print(f"   laws at this r: same-site 31/48 r={31 / 48 * r:.5f}, displaced 0.000973 r={0.000972705 * r:.6f}")


report(1.0, 1 / (2 + math.sqrt(2)), math.pi / 4, "flat-band point t2=t1/(2+sqrt2)")
report(1.0, 1 / math.sqrt(2) / 2 * 2, math.pi / 4, "t2=t1/sqrt2 (|h| isotropic at corners)")
for t2 in (0.2, 0.5, 1.0, 1.5):
    report(1.0, t2, math.pi / 4, f"t2={t2}")
