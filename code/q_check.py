"""q_check.py: numerical sanity checks for proof_Q.md. Not part of any proof.

A. Lemma A (weighted flux identity) on the whole torus, where it reads
     int chi(t) F + 2 int theta'(t) t^3 (|p|^2 - |q|^2) = 2 pi C
   for every unit vector e and all thresholds 0 < tau1 < tau2 (chi = 1 - theta).
B. Lemma A on the complement Omega of a disc around the zero of t_e, where the
   defect is 0, the consequence
     int theta' t^3 |p|^2 <= int theta' t^3 |q|^2 + int chi e_z,
   and the bound  int_Omega |d_z V|^2 <= K int_Omega e_z  of Lemma B.
C. Weierstrass zeta of the lattice 2 pi Z^2: periodicity of zeta(z-a) - zeta(z).

CPU only, two threads, about 10 s.  Usage: python q_check.py
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")
import numpy as np


def model(kx, ky, eps, v, g, Delta, flip):
    """Family A of proof_extremal.md (three bands, range 1). Returns H, dH/dkx, dH/dky."""
    sy = -1.0 if flip else 1.0
    z = np.sin(kx) + 1j * sy * np.sin(ky)
    zx = np.cos(kx) + 0j * ky
    zy = 1j * sy * np.cos(ky) + 0j * kx
    m = 2 - np.cos(kx) - np.cos(ky)
    mx = np.sin(kx) + 0 * ky
    my = np.sin(ky) + 0 * kx
    sh = kx.shape + (3, 3)
    H = np.zeros(sh, complex); Hx = np.zeros(sh, complex); Hy = np.zeros(sh, complex)
    for (A, zz, mm) in ((H, z, m), (Hx, zx, mx), (Hy, zy, my)):
        const = 1.0 if A is H else 0.0
        A[..., 0, 0] = -eps * const + mm
        A[..., 1, 1] = eps * const - mm
        A[..., 2, 2] = Delta * const + mm
        A[..., 0, 1] = v * np.conj(zz); A[..., 1, 0] = v * zz
        A[..., 1, 2] = g * np.conj(zz); A[..., 2, 1] = g * zz
    return H, Hx, Hy


def band(L, eps, v, g, Delta, flip):
    k = 2 * np.pi * np.arange(L) / L - np.pi
    kx, ky = np.meshgrid(k, k, indexing="ij")
    H, Hx, Hy = model(kx, ky, eps, v, g, Delta, flip)
    E, U = np.linalg.eigh(H)
    psi = U[..., :, 0]
    Qd = []
    for dH in (Hx, Hy):
        w = np.einsum("...ij,...j->...i", dH, psi)
        out = np.zeros_like(psi)
        for n in (1, 2):
            un = U[..., :, n]
            c = np.einsum("...i,...i->...", np.conj(un), w) / (E[..., n] - E[..., 0])
            out -= un * c[..., None]
        Qd.append(out)
    Qz = (Qd[0] - 1j * Qd[1]) / 2      # Q d_z psi
    Qzb = (Qd[0] + 1j * Qd[1]) / 2     # Q d_zbar psi
    return kx, ky, psi, Qz, Qzb


def smooth_step(x):
    f = lambda u: np.where(u > 0, np.exp(-1.0 / np.maximum(u, 1e-300)), 0.0)
    df = lambda u: np.where(u > 1e-3, np.exp(-1.0 / np.maximum(u, 1e-3)) / np.maximum(u, 1e-3) ** 2, 0.0)
    a, b = f(x), f(1 - x)
    S = a / (a + b)
    dS = (df(x) * (a + b) - a * (df(x) - df(1 - x))) / (a + b) ** 2
    return S, dS


def pieces(psi, Qz, Qzb, e, tau1, tau2):
    ip = lambda a, b: np.einsum("...i,...i->...", np.conj(a), b)
    s = np.einsum("i,...i->...", np.conj(e), psi)
    t = np.abs(s) ** 2
    ez = np.sum(np.abs(Qz) ** 2, -1)
    ezb = np.sum(np.abs(Qzb) ** 2, -1)
    F = 2 * (ezb - ez)
    x = (t - tau1) / (tau2 - tau1)
    th, dth = smooth_step(x)
    dth = dth / (tau2 - tau1)
    ok = t > tau1 / 2
    ss = np.where(ok, s, 1.0)
    Y = psi / ss[..., None]
    eQz = np.einsum("i,...i->...", np.conj(e), Qz)
    eQzb = np.einsum("i,...i->...", np.conj(e), Qzb)
    dzY = Qz / ss[..., None] - psi * (eQz / ss ** 2)[..., None]
    dzbY = Qzb / ss[..., None] - psi * (eQzb / ss ** 2)[..., None]
    y = Y - e
    p = ip(y, dzbY); q = ip(y, dzY)
    dzt = -t ** 2 * (np.conj(p) + q)
    dzV = th[..., None] * dzY + (dth * dzt)[..., None] * Y
    z0 = lambda a: np.where(ok, a, 0.0)
    return dict(t=t, ez=ez, F=F, th=th, dth=dth, p2=z0(np.abs(p) ** 2), q2=z0(np.abs(q) ** 2),
                dzV2=z0(np.sum(np.abs(dzV) ** 2, -1)), supdth=dth.max())


def zeta_sq(z, M=400):
    """Weierstrass zeta of 2 pi (Z + iZ) by symmetric square summation."""
    n = np.arange(-M, M + 1)
    om = 2 * np.pi * (n[:, None] + 1j * n[None, :])
    om = om[om != 0]
    return 1 / z + np.sum(1 / (z - om))


def main():
    L = 400
    w = (2 * np.pi / L) ** 2
    pars = dict(eps=0.35, v=1.0, g=0.4, Delta=1.0)
    kx, ky, psi, Qz, Qzb = band(L, flip=False, **pars)
    C = (2 * (np.sum(np.abs(Qzb) ** 2) - np.sum(np.abs(Qz) ** 2))) * w / (2 * np.pi)
    if C < 0:
        kx, ky, psi, Qz, Qzb = band(L, flip=True, **pars)
        C = (2 * (np.sum(np.abs(Qzb) ** 2) - np.sum(np.abs(Qz) ** 2))) * w / (2 * np.pi)
    T = (2 / np.pi) * np.sum(np.abs(Qz) ** 2) * w
    print(f"model {pars}, L={L}: Chern number {C:.6f}, T = {T:.5f}")

    print("\nA. identity on the torus: (int chi F + 2 int theta' t^3 (|p|^2-|q|^2)) / (2 pi), expected C = 1")
    rng = np.random.default_rng(1)
    for trial in range(6):
        e = rng.normal(size=3) + 1j * rng.normal(size=3)
        e /= np.linalg.norm(e)
        for (t1, t2) in ((0.05, 0.1), (0.2, 0.5), (0.5, 0.8)):
            d = pieces(psi, Qz, Qzb, e, t1, t2)
            lhs = np.sum((1 - d["th"]) * d["F"] + 2 * d["dth"] * d["t"] ** 3 * (d["p2"] - d["q2"])) * w
            wrong = np.sum((1 - d["th"]) * d["F"] + 2 * d["dth"] * d["t"] ** 3 * (d["q2"] - d["p2"])) * w
            print(f"  e#{trial} tau=({t1},{t2}): {lhs/(2*np.pi):+.6f}   (with p,q exchanged: {wrong/(2*np.pi):+.4f})")

    print("\nB. disc D around the deepest zero of t_e and its complement Omega, random e;")
    print("   thresholds tau2 = 0.9 min_circle t, tau1 = tau2/2; rows where the layer {tau1<t<tau2} meets Omega are the test")
    rng = np.random.default_rng(7)
    shown = 0
    for trial in range(300):
        e = rng.normal(size=3) + 1j * rng.normal(size=3)
        e /= np.linalg.norm(e)
        t = np.abs(np.einsum("i,...i->...", np.conj(e), psi)) ** 2
        i0 = np.unravel_index(np.argmin(t), t.shape)
        dx = (kx - kx[i0] + np.pi) % (2 * np.pi) - np.pi
        dy = (ky - ky[i0] + np.pi) % (2 * np.pi) - np.pi
        r = np.hypot(dx, dy)
        for R in (0.5, 0.8, 1.1):
            ring = np.abs(r - R) < 0.04
            tmin = t[ring].min()
            t2, t1 = 0.9 * tmin, 0.45 * tmin
            Om = r >= R
            layer = np.sum(Om & (t < t2)) * w
            if layer < 0.01 or t2 < 0.01:
                continue
            d = pieces(psi, Qz, Qzb, e, t1, t2)
            dens = (1 - d["th"]) * d["F"] + 2 * d["dth"] * d["t"] ** 3 * (d["p2"] - d["q2"])
            dOm = np.sum(Om * dens) * w / (2 * np.pi)
            dD = np.sum(~Om * dens) * w / (2 * np.pi)
            Ip = np.sum(Om * d["dth"] * d["t"] ** 3 * d["p2"]) * w
            Iq = np.sum(Om * d["dth"] * d["t"] ** 3 * d["q2"]) * w
            Ichi = np.sum(Om * (1 - d["th"]) * d["ez"]) * w
            Iez = np.sum(Om * d["ez"]) * w
            IV = np.sum(Om * d["dzV2"]) * w
            K = 2 / t1 ** 2 + 8 * d["supdth"] ** 2 + 4 * d["supdth"]
            n = round(dOm)
            line = (f"  e#{trial} R={R} tau2={t2:.3f} |Omega & t<tau2|={layer:.2f}: defect/(2pi) on Omega {dOm:+.5f}, on D {dD:+.5f};")
            if n == 0:
                line += (f" int th' t^3|p|^2 = {Ip:.4e} <= {Iq + Ichi:.4e}: {Ip <= Iq + Ichi + 1e-9};"
                         f" int|dzV|^2/(K int e_z) = {IV/(K*Iez):.2e}")
            print(line)
            shown += 1
        if shown >= 8:
            break

    print("\nC. zeta(z-a) - zeta(z) for the lattice 2 pi (Z + iZ): periodicity")
    a = 0.3 + 0.2j
    for z in (1.1 + 0.4j, -2.0 + 2.5j):
        g0 = zeta_sq(z - a) - zeta_sq(z)
        g1 = zeta_sq(z + 2 * np.pi - a) - zeta_sq(z + 2 * np.pi)
        g2 = zeta_sq(z + 2j * np.pi - a) - zeta_sq(z + 2j * np.pi)
        print(f"  z={z}: g={g0:.6f}, shift 2pi: {abs(g1-g0):.1e}, shift 2pi i: {abs(g2-g0):.1e}")


if __name__ == "__main__":
    main()
