"""Kapit-Mueller model at flux 1/2 and its truncations: T, r, C of the lowest band.

Square lattice, one orbital per site, flux phi = 1/2 per plaquette. The
magnetic cell has two sites, so this is a two-band model with displaced
orbitals; in the sqrt(2) x sqrt(2) cell it is the delta = (0.5, 0.5) case of
offset.py, and hops with |d|^2 <= 2 fall inside "range 1" there.

Hop by d = (dx, dy) from a site at x: amplitude
    -W(d) exp(i 2 pi phi (x + dx/2) dy),  W = (-1)^(dx+dy+dx dy) exp(-(pi/2)(1-phi)|d|^2).
With all ranges the lowest band is an exactly flat lowest-Landau-level band
(T = 0); that is the external check of the position-aware convention used here.

Usage: python km.py
"""
import math

import numpy as np

PHI = 0.5


def hops(cut2, weights=None):
    out, R = [], int(math.isqrt(cut2)) + 1
    for dx in range(-R, R + 1):
        for dy in range(-R, R + 1):
            d2 = dx * dx + dy * dy
            if 0 < d2 <= cut2:
                w = (-1) ** (dx + dy + dx * dy) * math.exp(-(math.pi / 2) * (1 - PHI) * d2)
                if weights is not None:
                    w *= weights.get(d2, 1.0)
                out.append((dx, dy, w))
    return out


def measure(hp, L=240):
    kx = (np.arange(L) + 0.5) * math.pi / L                 # magnetic BZ: [0, pi) x [0, 2 pi)
    ky = (np.arange(2 * L) + 0.5) * 2 * math.pi / (2 * L)
    kx, ky = np.meshgrid(kx, ky, indexing="ij")
    H = np.zeros(kx.shape + (2, 2), complex)
    Hx, Hy = np.zeros_like(H), np.zeros_like(H)
    for a in (0, 1):
        for dx, dy, w in hp:
            b = (a + dx) % 2
            amp = -w * np.exp(1j * 2 * math.pi * PHI * (a + dx / 2) * dy) * np.exp(1j * (kx * dx + ky * dy))
            H[..., b, a] += amp
            Hx[..., b, a] += 1j * dx * amp
            Hy[..., b, a] += 1j * dy * amp
    herm = np.abs(H - np.conj(np.swapaxes(H, -1, -2))).max()
    E, U = np.linalg.eigh(H)
    Ud = np.conj(np.swapaxes(U, -1, -2))
    vx, vy = (Ud @ Hx @ U)[..., 0, 1], (Ud @ Hy @ U)[..., 0, 1]
    dE = E[..., 1] - E[..., 0]
    trg = (np.abs(vx) ** 2 + np.abs(vy) ** 2) / dE**2
    om = -2 * (vx * np.conj(vy)).imag / dE**2
    area = 2 * math.pi**2
    C = area * om.mean() / (2 * math.pi)
    T = area * trg.mean() / (2 * math.pi) - abs(C)
    flat = (E[..., 0].max() - E[..., 0].min()) / dE.min()
    return dict(T=T, C=C, r=dE.min() / dE.max(), lower_band_width_over_gap=flat, herm_err=herm)


if __name__ == "__main__":
    for cut2 in (1, 2, 4, 5, 8, 9, 13, 36):
        m = measure(hops(cut2))
        print(f"|d|^2 <= {cut2:2d}: C={m['C']:+.4f} T={m['T']:.3e} r={m['r']:.4f} "
              f"lower-band width/gap={m['lower_band_width_over_gap']:.2e} herm={m['herm_err']:.1e}", flush=True)
