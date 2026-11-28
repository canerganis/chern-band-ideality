"""Unprojected exact diagonalisation: bosons on all orbitals, kinetic term kept, finite U.

Modes are (k, a), index k*norb + a. H = sum_k H_ab(k) b+_ka b_kb
  + (U/2Nk) sum_{k1+k2=k3+k4} sum_ab b+_k1a b+_k2b b_k3b b_k4a   (on-site, total density).
Stars-and-bars coding as in fci_boson.py.

usage: python fci_boson_full.py model N1 N2 Np rho U1,U2,... [flat G | h0]
  model = two | three
  flat G : replace H by -G * P(lower/middle band) (validation against the projected code, G >> U)
  env TH=tx,ty : shift of the momentum mesh (flux insertion)
  h0     : two only, add the best range-1 scalar h0(k) flattening the lower band (least squares)
"""
import sys, time, os
import numpy as np
import numba as nb
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh
import fci_ed as F
from fci_boson import decode, encode


@nb.njit(cache=True)
def build_basis(Nm, norb, Np, N1, N2, target):
    nbits = Nm + Np - 1
    lim = 1 << nbits
    occ = np.zeros(Nm, dtype=np.int64)
    out = np.empty(0, dtype=np.int64)
    for rnd in range(2):
        count = 0
        s = (1 << Np) - 1
        while s < lim:
            decode(s, Nm, occ)
            a = 0; b = 0
            for i in range(Nm):
                k = i // norb
                a += occ[i] * (k // N2); b += occ[i] * (k % N2)
            if (a % N1) * N2 + (b % N2) == target:
                if rnd == 1:
                    out[count] = s
                count += 1
            c = s & -s
            r = s + c
            s = (((r ^ s) >> 2) // c) | r
        if rnd == 0:
            out = np.empty(count, dtype=np.int64)
    return out


@nb.njit(cache=True)
def count_or_fill(basis, Nm, norb, Nk, add, Hk, U, rows, cols, vals, fill):
    n = len(basis)
    occ = np.zeros(Nm, dtype=np.int64)
    nz = 0
    for idx in range(n):
        decode(basis[idx], Nm, occ)
        # kinetic
        for m in range(Nm):
            if occ[m] == 0:
                continue
            k = m // norb; b = m % norb
            f1 = np.sqrt(occ[m] * 1.0)
            occ[m] -= 1
            for a in range(norb):
                h = Hk[k, a, b]
                if h == 0:
                    continue
                m2 = k * norb + a
                amp = h * f1 * np.sqrt(occ[m2] + 1.0)
                occ[m2] += 1
                if fill:
                    rows[nz] = F._find(basis, encode(occ, Nm)); cols[nz] = idx; vals[nz] = amp
                nz += 1
                occ[m2] -= 1
            occ[m] += 1
        if U == 0:
            continue
        # interaction: b+_{k1 a} b+_{k2 b} b_{k3 b} b_{k4 a}
        for m4 in range(Nm):
            if occ[m4] == 0:
                continue
            k4 = m4 // norb; a = m4 % norb
            f4 = np.sqrt(occ[m4] * 1.0)
            occ[m4] -= 1
            for m3 in range(Nm):
                if occ[m3] == 0:
                    continue
                k3 = m3 // norb; b = m3 % norb
                f3 = np.sqrt(occ[m3] * 1.0)
                occ[m3] -= 1
                K = add[k3, k4]
                for k1 in range(Nk):
                    k2 = -1
                    for kk in range(Nk):
                        if add[k1, kk] == K:
                            k2 = kk
                            break
                    m2 = k2 * norb + b
                    f2 = np.sqrt(occ[m2] + 1.0)
                    occ[m2] += 1
                    m1 = k1 * norb + a
                    f1 = np.sqrt(occ[m1] + 1.0)
                    occ[m1] += 1
                    if fill:
                        rows[nz] = F._find(basis, encode(occ, Nm)); cols[nz] = idx
                        vals[nz] = U / (2 * Nk) * f1 * f2 * f3 * f4
                    nz += 1
                    occ[m1] -= 1; occ[m2] -= 1
                occ[m3] += 1
            occ[m4] += 1
    return nz


class Full:
    def __init__(self, Hk, N1, N2):
        self.N1, self.N2, self.Nk = N1, N2, N1 * N2
        self.norb = Hk.shape[1]; self.Nm = self.Nk * self.norb
        self.Hk = np.ascontiguousarray(Hk)
        n1 = np.arange(self.Nk) // N2; n2 = np.arange(self.Nk) % N2
        self.add = (((n1[:, None] + n1[None, :]) % N1) * N2 + (n2[:, None] + n2[None, :]) % N2).astype(np.int64)

    def sector(self, Np, K, U, nev=3):
        basis = build_basis(self.Nm, self.norb, Np, self.N1, self.N2, K)
        n = len(basis)
        e = np.empty(0, dtype=np.int64); ev = np.empty(0, dtype=np.complex128)
        nz = count_or_fill(basis, self.Nm, self.norb, self.Nk, self.add, self.Hk, U, e, e, ev, False)
        rows = np.empty(nz, dtype=np.int64); cols = np.empty(nz, dtype=np.int64); vals = np.empty(nz, dtype=np.complex128)
        count_or_fill(basis, self.Nm, self.norb, self.Nk, self.add, self.Hk, U, rows, cols, vals, True)
        H = csr_matrix((vals, (rows, cols)), shape=(n, n))
        err = abs(H - H.getH()).max()
        assert err < 1e-9, err
        if n <= 1200:
            return np.linalg.eigvalsh(H.toarray())[:nev]
        w = eigsh(H, k=nev, which="SA", tol=1e-10, ncv=max(40, 6 * nev), return_eigenvectors=False)
        return np.sort(w)

    def spectrum(self, Np, U, nev=3):
        return {K: self.sector(Np, K, U, nev) for K in range(self.Nk)}


def best_h0(hfun, band=0, L=48):
    """Least-squares range-1 real even scalar h0(k) making E_band + h0 flat. Returns coefficients on cos(m kx + n ky)."""
    ks = 2 * np.pi * np.arange(L) / L
    KX, KY = np.meshgrid(ks, ks, indexing="ij")
    E = np.array([[np.linalg.eigvalsh(hfun(KX[i, j], KY[i, j]))[band] for j in range(L)] for i in range(L)])
    basis = [(1, 0), (0, 1), (1, 1), (1, -1)]
    A = np.stack([np.cos(m * KX + n * KY).ravel() for m, n in basis] + [np.ones(L * L)], axis=1)
    c, *_ = np.linalg.lstsq(A, -E.ravel(), rcond=None)
    return basis, c[:-1]


if __name__ == "__main__":
    nb.set_num_threads(4)
    model, N1, N2, Np, rho = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
    Us = [float(x) for x in sys.argv[6].split(",")]
    mode = sys.argv[7] if len(sys.argv) > 7 else ""
    if model == "two":
        hf0, band = (lambda kx, ky: F.h_two(kx, ky, rho)), 0
    else:
        hf0, band = (lambda kx, ky: F.h_three(kx, ky, rho)), 1
    hf = hf0
    if mode == "h0":
        bs, c = best_h0(hf0, band)
        hf = lambda kx, ky: hf0(kx, ky) + sum(ci * np.cos(m * kx + n * ky) for (m, n), ci in zip(bs, c)) * np.eye(2)
        print("h0 coefficients", dict(zip(bs, np.round(c, 4))))
    g = F.geometry(hf, band, 200)
    print(f"{model} rho={rho} {mode}: C={g['C']:+.2f} T={g['T']:.4f} direct gap={g['gap']:.4f} indirect={g['indirect']:.4f} "
          f"band width={g['width']:.4f} Wtot={g['Wtot']:.4f}", flush=True)
    th = tuple(float(x) for x in os.environ.get("TH", "0,0").split(","))  # mesh shift (flux), in units of one quantum
    print("  twist", th)
    kx, ky = F.mesh(N1, N2, th)
    Hk = np.array([hf(kx[i], ky[i]) for i in range(len(kx))])
    shift = 0.0
    if mode == "flat":
        G = float(sys.argv[8])
        for i in range(len(kx)):
            w, v = np.linalg.eigh(Hk[i])
            Hk[i] = -G * np.outer(v[:, band], v[:, band].conj())
        shift = G * Np
    else:
        w = np.array([np.linalg.eigvalsh(h) for h in Hk])
        print(f"  mesh: band min {w[:, band].min():.4f} max {w[:, band].max():.4f}", flush=True)
    P = Full(Hk, N1, N2)
    for U in Us:
        t0 = time.time()
        spec = P.spectrum(Np, U)
        lv = sorted((e + shift, K) for K, ww in spec.items() for e in ww)
        spread = lv[1][0] - lv[0][0]; gap = lv[2][0] - lv[1][0]
        s = " ".join(f"({K//N2},{K%N2}){e:.5f}" for e, K in lv[:7])
        print(f"U={U:g}: E0={lv[0][0]:.6f} spread2={spread:.6f} gap={gap:.6f} ratio={gap/max(spread,1e-12):.2f} {time.time()-t0:.0f}s", flush=True)
        print("   lowest:", s, flush=True)
