"""Leading coefficient of the three band middle band family (three_band.py).
T/rho^2 -> c(mu,kap) = (2/pi) * int |d_zbar a|^2 + |d_zbar b|^2 + mu^2/6,
a = conj(q)/D, b = 2m/D, D = |q|^2 + 2(kap-1)m^2. Gap = rho. W = width at rho = 0.
"""
import numpy as np

def coeff(mu, kap, L=1024):
    k = 2*np.pi*(np.arange(L)+0.5)/L
    x, y = np.meshgrid(k, k, indexing="ij")
    sx, sy, cx, cy = np.sin(x), np.sin(y), np.cos(x), np.cos(y)
    q = sx + 1j*sy; m = mu*(2-cx-cy)
    dz = lambda fx, fy: 0.5*(fx + 1j*fy)
    D = sx**2 + sy**2 + 2*(kap-1)*m*m
    D_zb = dz(2*sx*cx + 4*(kap-1)*m*mu*sx, 2*sy*cy + 4*(kap-1)*m*mu*sy)
    a_zb = dz(cx, -1j*cy)/D - np.conj(q)*D_zb/D**2
    b_zb = 2*dz(mu*sx, mu*sy)/D - 2*m*D_zb/D**2
    far = 2/np.pi*(abs(a_zb)**2 + abs(b_zb)**2).sum()*(k[1]-k[0])**2
    # spectrum at rho = 0: -m and eigenvalues of [[m,-qb],[-q,-kap m]]
    tr = (1-kap)*m/2; rad = np.sqrt(((1+kap)*m/2)**2 + abs(q)**2)
    hi = max((tr+rad).max(), (-m).max()); lo = min((tr-rad).min(), (-m).min())
    return far + mu*mu/6, hi-lo

if __name__ == "__main__":
    best = None
    for mu in np.arange(0.15, 0.61, 0.05):
        for kap in (2, 2.5, 3, 3.5, 4, 5, 6, 8):
            c, W = coeff(mu, kap, 512)
            if best is None or c*W*W < best[0]: best = (c*W*W, mu, kap, c, W)
            print(f"mu={mu:.2f} kap={kap:<4} c={c:.4f} W={W:.3f} c*W^2={c*W*W:.2f}")
    print("best", best)
