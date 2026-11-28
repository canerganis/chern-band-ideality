"""Numerical sanity checks for proof_rigidity.md. Nothing here is part of a proof.

Maps: two band maps n = h/|h| on the torus, T = (1/8pi) int |grad n|^2 - 1,
tr g = |grad n|^2 / 4, energy int tr g = 2 pi (1 + T).

lambda_pi = smallest radius rho such that some disc of radius rho carries energy pi.
Lam2      = max tr g.

Modes
  clean   : bubble family h = (rho sin kx, rho sin ky, f - rho^2), f = (2 - cos kx - cos ky)/2.
            Expected bubble size 2 rho. Reports T / lambda_pi^2 (theory: liminf >= 1/(2 pi) = 0.1592)
            and T * Lam2 (theory: liminf >= 1/pi = 0.3183).
  ripple  : the same bubble with a fine ripple of small energy on its flank, so that
            Lam2 is much larger than 1/lambda_pi^2. Grid refinement included.
  circle  : the Stokes step of Lemma 8 for the clean bubble (X empty): 2 |int_Omega (small derivative of w')|
            against the predicted circle term 2 pi lam and against the Cauchy Schwarz bound.
            The family has degree -1, so the small derivative is picked numerically (reflected orientation).
  all     : the three above.

CPU only. Each mode runs well under two minutes.
"""
import sys
import time
import numpy as np


def grid(L):
    k = 2 * np.pi * np.arange(L) / L - np.pi
    return np.meshgrid(k, k, indexing="ij")


def h_clean(kx, ky, rho, mu=None):
    if mu is None:
        mu = rho * rho
    h = np.stack([rho * np.sin(kx), rho * np.sin(ky), (2 - np.cos(kx) - np.cos(ky)) / 2 - mu])
    hx = np.stack([rho * np.cos(kx), np.zeros_like(kx), np.sin(kx) / 2])
    hy = np.stack([np.zeros_like(kx), rho * np.cos(ky), np.sin(ky) / 2])
    return h, hx, hy


def add_ripple(kx, ky, h, hx, hy, eps, M, sig, a, b):
    """h += eps * chi(k) * cos(M kx) * e2, chi a periodic Gaussian centred at (a, b).

    At (a, b) = (0.6, 0) the vector h points along e1, so a ripple along e2 turns the direction n.
    """
    chi = np.exp((np.cos(kx - a) + np.cos(ky - b) - 2) / sig**2)
    chix = -np.sin(kx - a) / sig**2 * chi
    chiy = -np.sin(ky - b) / sig**2 * chi
    c, s = np.cos(M * kx), np.sin(M * kx)
    h[1] += eps * chi * c
    hx[1] += eps * (chix * c - M * chi * s)
    hy[1] += eps * chiy * c
    return h, hx, hy


def densities(h, hx, hy):
    """tr g, the area density J (signed, int J = 4 pi deg), both exact pointwise."""
    nrm = np.sqrt((h * h).sum(0))
    n = h / nrm
    nx = (hx - n * (n * hx).sum(0)) / nrm
    ny = (hy - n * (n * hy).sum(0)) / nrm
    trg = ((nx * nx).sum(0) + (ny * ny).sum(0)) / 4
    J = (n * np.cross(nx, ny, axis=0)).sum(0)
    return n, trg, J


def lambda_pi(trg, L, target=np.pi):
    """smallest radius whose best disc carries energy target; anti-aliased disc kernel, FFT."""
    dk = 2 * np.pi / L
    F = np.fft.rfft2(trg)
    j = np.arange(L)
    j = np.minimum(j, L - j) * dk
    R = np.sqrt(j[:, None] ** 2 + j[None, :] ** 2)

    def Q(r):
        ker = np.clip((r - R) / dk + 0.5, 0.0, 1.0)
        conv = np.fft.irfft2(F * np.fft.rfft2(ker), s=(L, L))
        return conv.max() * dk * dk

    lo, hi = dk, np.pi
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        if Q(mid) >= target:
            hi = mid
        else:
            lo = mid
    return hi


def report(name, L, h, hx, hy):
    n, trg, J = densities(h, hx, hy)
    dk = 2 * np.pi / L
    E = trg.sum() * dk * dk
    deg = J.sum() * dk * dk / (4 * np.pi)
    T = E / (2 * np.pi) - 1
    Lam2 = trg.max()
    lam = lambda_pi(trg, L)
    print(f"{name:34s} L={L:5d} deg={deg:+.5f} T={T:.6f} lam_pi={lam:.5f} Lam2={Lam2:9.3f} "
          f"T/lam_pi^2={T/lam**2:.4f} T*Lam2={T*Lam2:.4f} lam_pi^2*Lam2={lam*lam*Lam2:.3f}")
    return T, lam, Lam2


def mode_clean():
    print("clean bubble family, bubble size 2 rho; theory: liminf T/lam_pi^2 >= 0.1592, liminf T*Lam2 >= 0.3183")
    for rho, L in [(0.4, 512), (0.3, 512), (0.2, 512), (0.2, 1024), (0.1, 1024), (0.05, 1024), (0.05, 2048), (0.025, 2048)]:
        kx, ky = grid(L)
        report(f"rho={rho}", L, *h_clean(kx, ky, rho))
    print("off the conformal point (mu = t rho^2, t != 1 is not a bubble, T does not tend to 0):")
    for t in [0.5, 2.0]:
        kx, ky = grid(1024)
        report(f"rho=0.1 mu={t}*rho^2", 1024, *h_clean(kx, ky, 0.1, mu=t * 0.01))


def mode_ripple():
    print("bubble rho=0.3 (size 0.6) with a fine ripple on its flank; Lam2 of the clean bubble is 1/(2 rho^2) = 5.56")
    rho = 0.3
    for eps, M, sig in [(0.0, 0, 0.1), (0.005, 160, 0.05), (0.01, 160, 0.05), (0.02, 160, 0.04), (0.02, 240, 0.03), (0.04, 240, 0.02)]:
        for L in ([1024] if eps == 0 else [1024, 2048]):
            kx, ky = grid(L)
            h, hx, hy = h_clean(kx, ky, rho)
            if eps > 0:
                h, hx, hy = add_ripple(kx, ky, h, hx, hy, eps, M, sig, 0.6, 0.0)
            report(f"eps={eps} M={M} sig={sig}", L, h, hx, hy)
            del h, hx, hy


def mode_circle():
    """Stokes identity of Lemma B' for the clean bubble, pole at the image of the bubble centre.

    Coordinate w' = (n1 + i n2)/(1 + n3): pole at n = -z, which is the image of the bubble centre k = 0.
    For the limiting bubble w' = lam / conj(k), so B = 1 in units of lam and the circle term is 2 pi lam.
    Here X is empty, so 2 |int_Omega d w'| = |oint_{dY} w' dzbar| and the proof bounds it by
    (2 pi T weight)^(1/2), weight = int_Omega (1 + |w'|^2)^2.
    """
    print("Stokes step: 2|int_Omega (small derivative of w')| against 2 pi lam and against the Cauchy Schwarz bound")
    for rho, L in [(0.2, 1024), (0.1, 2048), (0.05, 2048)]:
        kx, ky = grid(L)
        h, hx, hy = h_clean(kx, ky, rho)
        n, trg, J = densities(h, hx, hy)
        nrm = np.sqrt((h * h).sum(0))
        nx = (hx - n * (n * hx).sum(0)) / nrm
        ny = (hy - n * (n * hy).sum(0)) / nrm
        dk = 2 * np.pi / L
        T = trg.sum() * dk * dk / (2 * np.pi) - 1
        den = 1 + n[2]
        W = 2.0
        ok = den > 2.0 / (1 + W * W) + 0.0  # |w'| < W  <=>  1 + n3 > 2/(1 + W^2)
        den = np.where(ok, den, 1.0)
        w = (n[0] + 1j * n[1]) / den
        wx = (nx[0] + 1j * nx[1]) / den - w * nx[2] / den
        wy = (ny[0] + 1j * ny[1]) / den - w * ny[2] / den
        dzw = 0.5 * (wx - 1j * wy) * ok
        dzbw = 0.5 * (wx + 1j * wy) * ok
        a1 = (np.abs(dzw) ** 2).sum()
        a2 = (np.abs(dzbw) ** 2).sum()
        small = dzw if a1 < a2 else dzbw
        bulk = abs(small.sum() * dk * dk)
        weight = (((1 + np.abs(w) ** 2) ** 2) * ok).sum() * dk * dk
        lam = 2 * rho
        print(f"rho={rho} L={L} T={T:.6f} 2|int|={2*bulk:.5f} 2 pi lam={2*np.pi*lam:.5f} "
              f"ratio={2*bulk/(2*np.pi*lam):.4f} bound={np.sqrt(2*np.pi*T*weight):.5f} weight/(4 pi^2)={weight/(4*np.pi**2):.4f}")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    if mode in ("clean", "all"):
        mode_clean()
    if mode in ("ripple", "all"):
        mode_ripple()
    if mode in ("circle", "all"):
        mode_circle()
    print(f"time {time.time()-t0:.1f} s")
