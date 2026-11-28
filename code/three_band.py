"""Three orbitals at the same position, middle band.
H = [[m, 0, -conj(q)], [0, -m, rho], [-q, rho, -kap*m]]
q = sin kx + i sin ky, m = mu*(2 - cos kx - cos ky).
Near k = 0 the middle band is (rho, q, 0): a holomorphic bubble of size rho
whose gap is linear in rho. Prints C, T, gap, total width, T/r, T/r^2.
"""
import sys
import numpy as np


def model(kx, ky, rho, mu=1.0, kap=2.0):
    q = np.sin(kx) + 1j * np.sin(ky)
    m = mu * (2 - np.cos(kx) - np.cos(ky))
    H = np.zeros(kx.shape + (3, 3), complex)
    H[..., 0, 0] = m
    H[..., 1, 1] = -m
    H[..., 2, 2] = -kap * m
    H[..., 0, 2] = -np.conj(q)
    H[..., 2, 0] = -q
    H[..., 1, 2] = rho
    H[..., 2, 1] = rho
    return H


def measure(Hfun, L, band=1, chunk=256):
    k = 2 * np.pi * np.arange(L) / L
    U = np.empty((L, L, Hfun(k[:1, None], k[None, :1]).shape[-1]), complex)
    gap = np.inf
    lo, hi = np.inf, -np.inf
    for i in range(0, L, chunk):
        kx, ky = np.meshgrid(k[i:i + chunk], k, indexing="ij")
        w, v = np.linalg.eigh(Hfun(kx, ky))
        U[i:i + chunk] = v[..., band]
        n = w.shape[-1]
        if band > 0:
            gap = min(gap, (w[..., band] - w[..., band - 1]).min())
        if band < n - 1:
            gap = min(gap, (w[..., band + 1] - w[..., band]).min())
        lo, hi = min(lo, w.min()), max(hi, w.max())
    ox = np.einsum("xyi,xyi->xy", U.conj(), np.roll(U, -1, 0))
    oy = np.einsum("xyi,xyi->xy", U.conj(), np.roll(U, -1, 1))
    trg = (1 - abs(ox) ** 2).sum() + (1 - abs(oy) ** 2).sum()
    F = np.angle(ox * np.roll(oy, -1, 0) * np.roll(ox, -1, 1).conj() * oy.conj())
    C = F.sum() / (2 * np.pi)
    return C, trg / (2 * np.pi) - abs(C), gap, hi - lo


if __name__ == "__main__":
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 1024
    print("rho      C      T          gap       W       r=gap/W   T/r      T/r^2")
    for rho in (0.4, 0.28, 0.2, 0.14, 0.1, 0.07, 0.05):
        C, T, g, W = measure(lambda a, b: model(a, b, rho), L)
        r = g / W
        print(f"{rho:<8.3f} {C:+.3f} {T:.4e} {g:.5f} {W:.4f} {r:.5f} {T/r:.4f} {T/r**2:.3f}", flush=True)
