"""Band-projected exact diagonalisation for bosons in one band (flat-band limit). Conventions of fci_ed.py.

A state with occupations n_0..n_{Nk-1} is coded as the stars-and-bars bitstring
(n_0 ones, a zero, n_1 ones, a zero, ...), Np ones among Nk + Np - 1 bits.
H = sum over ordered (1,2,3,4) of W(1,2,3,4) b+_1 b+_2 b_3 b_4, W as in fci_ed.py.
"""
import numpy as np
import numba as nb
from scipy.sparse.linalg import LinearOperator, eigsh
import fci_ed as F


def pair_tables(N1, N2, kx, ky, u, terms):
    Nk = N1 * N2
    n1 = np.arange(Nk) // N2; n2 = np.arange(Nk) % N2
    add = ((n1[:, None] + n1[None, :]) % N1) * N2 + (n2[:, None] + n2[None, :]) % N2
    Fs = []
    for (a, b, d, V) in terms:
        ph = np.exp(-1j * ((kx[None, :] - kx[:, None]) * d[0] + (ky[None, :] - ky[:, None]) * d[1]))
        Fm = np.conj(u[:, a])[:, None] * u[:, a][None, :] * ph
        Gm = np.conj(u[:, b])[:, None] * u[:, b][None, :]
        Fs.append((V / Nk, Fm, Gm))
    pi_, pj_, start, Ms = [], [], [0], []
    pairidx = -np.ones((Nk, Nk), dtype=np.int64)
    idx = np.arange(Nk)
    for K in range(Nk):
        ii, jj = np.where((add == K) & (idx[:, None] <= idx[None, :]))
        npair = len(ii)
        pairidx[ii, jj] = np.arange(npair)
        A1, A2, B3, B4 = ii[:, None], jj[:, None], ii[None, :], jj[None, :]
        M = np.zeros((npair, npair), dtype=complex)
        for (c, Fm, Gm) in Fs:
            Wf = lambda p1, p2, p3, p4: c * Fm[p1, p4] * Gm[p2, p3]
            M += Wf(A1, A2, B3, B4) + Wf(A2, A1, B3, B4) + Wf(A1, A2, B4, B3) + Wf(A2, A1, B4, B3)
        cf = np.where(ii == jj, 0.5, 1.0)
        M *= cf[:, None] * cf[None, :]
        Ms.append(M.ravel()); pi_.append(ii); pj_.append(jj); start.append(start[-1] + npair)
    moff = np.zeros(Nk + 1, dtype=np.int64)
    for K in range(Nk):
        moff[K + 1] = moff[K] + len(Ms[K])
    return (add.astype(np.int64), np.concatenate(pi_).astype(np.int64), np.concatenate(pj_).astype(np.int64),
            np.array(start, dtype=np.int64), np.concatenate(Ms), moff, pairidx)


@nb.njit(cache=True)
def decode(code, Nk, occ):
    k = 0
    for i in range(Nk):
        occ[i] = 0
    while k < Nk - 1 or code:
        if code & 1:
            occ[k] += 1
        else:
            k += 1
            if k >= Nk:
                break
        code >>= 1


@nb.njit(cache=True)
def encode(occ, Nk):
    code = 0
    pos = 0
    for k in range(Nk):
        for _ in range(occ[k]):
            code |= 1 << pos
            pos += 1
        pos += 1
    return code


@nb.njit(cache=True)
def build_basis(Nk, Np, N1, N2, target):
    nbits = Nk + Np - 1
    lim = 1 << nbits
    occ = np.zeros(Nk, dtype=np.int64)
    out = np.empty(0, dtype=np.int64)
    for rnd in range(2):
        count = 0
        s = (1 << Np) - 1
        while s < lim:
            decode(s, Nk, occ)
            a = 0; b = 0
            for i in range(Nk):
                a += occ[i] * (i // N2); b += occ[i] * (i % N2)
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


@nb.njit(parallel=True, cache=True)
def matvec(x, basis, Nk, add, pi_, pj_, start, M, moff, pairidx):
    n = len(basis)
    y = np.zeros(n, dtype=np.complex128)
    for idx in nb.prange(n):
        occ = np.zeros(Nk, dtype=np.int64)
        decode(basis[idx], Nk, occ)
        acc = 0j
        for k3 in range(Nk):
            if occ[k3] == 0:
                continue
            for k4 in range(k3, Nk):
                if k4 == k3:
                    if occ[k3] < 2:
                        continue
                    f34 = np.sqrt(occ[k3] * (occ[k3] - 1.0))
                else:
                    if occ[k4] == 0:
                        continue
                    f34 = np.sqrt(occ[k3] * 1.0 * occ[k4])
                K = add[k3, k4]
                pin = pairidx[k3, k4]
                occ[k3] -= 1; occ[k4] -= 1
                npair = start[K + 1] - start[K]
                for p in range(npair):
                    k1 = pi_[start[K] + p]; k2 = pj_[start[K] + p]
                    if k1 == k2:
                        f12 = np.sqrt((occ[k1] + 1.0) * (occ[k1] + 2.0))
                    else:
                        f12 = np.sqrt((occ[k1] + 1.0) * (occ[k2] + 1.0))
                    occ[k1] += 1; occ[k2] += 1
                    j = F._find(basis, encode(occ, Nk))
                    occ[k1] -= 1; occ[k2] -= 1
                    amp = M[moff[K] + p * npair + pin] * f12 * f34
                    acc += np.conj(amp) * x[j]
                occ[k3] += 1; occ[k4] += 1
        y[idx] = acc
    return y


class Projected:
    def __init__(self, hfun, band, N1, N2, terms, th=(0.0, 0.0)):
        self.N1, self.N2, self.Nk = N1, N2, N1 * N2
        kx, ky, E, u = F.band_on_mesh(hfun, band, N1, N2, th)
        self.tab = pair_tables(N1, N2, kx, ky, u, terms)

    def sector(self, Np, K, nev=4):
        basis = build_basis(self.Nk, Np, self.N1, self.N2, K)
        n = len(basis)
        add, pi_, pj_, st, M, moff, pidx = self.tab
        mv = lambda x: matvec(np.ascontiguousarray(x, dtype=np.complex128).ravel(), basis, self.Nk,
                              add, pi_, pj_, st, M, moff, pidx)
        if n <= 1500:
            Hd = np.zeros((n, n), dtype=complex)
            for i in range(n):
                e = np.zeros(n, dtype=complex); e[i] = 1
                Hd[:, i] = mv(e)
            assert np.abs(Hd - Hd.conj().T).max() < 1e-9
            w = np.linalg.eigvalsh(Hd)
            return w[:nev]
        op = LinearOperator((n, n), matvec=mv, dtype=np.complex128)
        w = eigsh(op, k=nev, which="SA", tol=1e-9, ncv=max(30, 4 * nev), return_eigenvectors=False)
        return np.sort(w)

    def spectrum(self, Np, nev=4):
        return {K: self.sector(Np, K, nev) for K in range(self.Nk)}


def onsite_terms(norb, U=1.0):
    """(U/2) n (n - 1) with n the total density on a site (all orbitals at the same position)."""
    return [(a, b, (0, 0), U / 2) for a in range(norb) for b in range(norb)]


def report(spec, N2, ndeg=2, nshow=8):
    lv = sorted((e, K) for K, w in spec.items() for e in w)
    spread = lv[ndeg - 1][0] - lv[0][0]; gap = lv[ndeg][0] - lv[ndeg - 1][0]
    s = " ".join(f"({K//N2},{K%N2}){e:.5f}" for e, K in lv[:nshow])
    return lv[0][0], spread, gap, s
