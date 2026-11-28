"""Band-projected exact diagonalisation for spinless fermions in one Chern band.

Conventions. Cells R on an N1 x N2 torus, orbitals a. c_{R,a} = Nk^{-1/2} sum_k e^{ik.R} c_{k,a}.
Bloch matrix in the periodic gauge: H(k)_ab = sum_d t_{ab,d} e^{-ik.d}.
Interaction: sum over terms (a, b, d, V) of V sum_R n_{R,a} n_{R+d,b}, normal ordered.
Projected two-body amplitude for g+_1 g+_2 g_3 g_4:
  W(1,2,3,4) = (1/Nk) sum_terms V e^{-i(k4-k1).d} conj(u_a(k1)) conj(u_b(k2)) u_b(k3) u_a(k4).
Mesh: k = 2 pi ((n1 + th1)/N1, (n2 + th2)/N2), index n1*N2 + n2.
"""
import numpy as np
import numba as nb
from scipy.sparse.linalg import LinearOperator, eigsh

SQ2 = np.sqrt(2.0)


# ---------------------------------------------------------------- models
def h_three(kx, ky, rho, mu=0.3, kappa=4.0, flat=True):
    """Three-orbital nearest-neighbour model of three_band.md, optionally H + m."""
    q = np.sin(kx) + 1j * np.sin(ky)
    m = mu * (2 - np.cos(kx) - np.cos(ky))
    H = np.array([[m, 0, -np.conj(q)], [0, -m, rho], [-q, rho, -kappa * m]], dtype=complex)
    if flat:
        H = H + m * np.eye(3)
    return H


def h_two(kx, ky, rho, b=11 / 32, mu=None):
    """Two-orbital range 1 family of proof.md Theorem 1: h = (rho q1, rho q2, p - mu), mu = rho^2/2."""
    mu = rho ** 2 / 2 if mu is None else mu
    cx, cy, sx, sy = np.cos(kx), np.cos(ky), np.sin(kx), np.sin(ky)
    p = (1 - cx) + (1 - cy) - 0.5 * (1 - cx) * (1 - cy)
    q1, q2 = sx * (1 - b + b * cy), sy * (1 - b + b * cx)
    hz = p - mu
    return np.array([[hz, rho * (q1 - 1j * q2)], [rho * (q1 + 1j * q2), -hz]], dtype=complex)


def h_checker(kx, ky, t1=1.0, t2=1 / (2 + SQ2), t3=1 / (2 + 2 * SQ2), phi=np.pi / 4):
    """Checkerboard model, periodic gauge (A at cell origin, B at (1/2, 1/2))."""
    dx = 4 * t1 * np.cos(phi) * np.cos(kx / 2) * np.cos(ky / 2)
    dy = 4 * t1 * np.sin(phi) * np.sin(kx / 2) * np.sin(ky / 2)
    dz = 2 * t2 * (np.cos(kx) - np.cos(ky))
    d0 = 4 * t3 * np.cos(kx) * np.cos(ky)
    off = (dx - 1j * dy) * np.exp(-0.5j * (kx + ky))
    return np.array([[d0 + dz, off], [np.conj(off), d0 - dz]], dtype=complex)


def terms_checker(V=1.0):
    return [(0, 1, d, V) for d in ((0, 0), (-1, 0), (0, -1), (-1, -1))]


def terms_colocated(norb, U=1.0, V=1.0):
    """U sum_{a<b} n_a n_b on site, V n_i n_j on nearest-neighbour sites (total density)."""
    t = []
    if U != 0:
        t += [(a, b, (0, 0), U) for a in range(norb) for b in range(a + 1, norb)]
    if V != 0:
        t += [(a, b, d, V) for a in range(norb) for b in range(norb) for d in ((1, 0), (0, 1))]
    return t


# ---------------------------------------------------------------- band data
def mesh(N1, N2, th=(0.0, 0.0)):
    n1, n2 = np.meshgrid(np.arange(N1), np.arange(N2), indexing="ij")
    kx = 2 * np.pi * (n1.ravel() + th[0]) / N1
    ky = 2 * np.pi * (n2.ravel() + th[1]) / N2
    return kx, ky


def band_on_mesh(hfun, band, N1, N2, th=(0.0, 0.0)):
    kx, ky = mesh(N1, N2, th)
    E = np.zeros(len(kx))
    u = np.zeros((len(kx), hfun(0.1, 0.2).shape[0]), dtype=complex)
    for i in range(len(kx)):
        w, v = np.linalg.eigh(hfun(kx[i], ky[i]))
        E[i] = w[band]
        u[i] = v[:, band]
    return kx, ky, E, u


def geometry(hfun, band, L=240):
    """Chern number, T = (1/2pi) int tr g - |C|, curvature spread, gaps, widths, on an L x L grid."""
    ks = 2 * np.pi * np.arange(L) / L
    KX, KY = np.meshgrid(ks, ks, indexing="ij")
    n = hfun(0.1, 0.2).shape[0]
    Hs = np.zeros((L, L, n, n), dtype=complex)
    for i in range(L):
        for j in range(L):
            Hs[i, j] = hfun(KX[i, j], KY[i, j])
    w, v = np.linalg.eigh(Hs)
    u = v[..., band]
    ux = np.roll(u, -1, axis=0)
    uy = np.roll(u, -1, axis=1)
    uxy = np.roll(ux, -1, axis=1)
    ov = lambda a, b: np.sum(np.conj(a) * b, axis=-1)
    l1, l2, l3, l4 = ov(u, ux), ov(ux, uxy), ov(uxy, uy), ov(uy, u)
    F = np.angle(l1 * l2 * l3 * l4)
    C = F.sum() / (2 * np.pi)
    # tr g dk^2 ~ (1 - |<u|ux>|^2) + (1 - |<u|uy>|^2)
    trg = (1 - np.abs(l1) ** 2) + (1 - np.abs(ov(u, uy)) ** 2)
    T = trg.sum() / (2 * np.pi) - abs(C)
    sigF = np.std(F) / abs(np.mean(F)) if abs(C) > 0.5 else np.nan
    E = w[..., band]
    gaps = []
    if band > 0:
        gaps.append((E - w[..., band - 1]).min())
    if band < n - 1:
        gaps.append((w[..., band + 1] - E).min())
    indirect = []
    if band > 0:
        indirect.append(E.min() - w[..., band - 1].max())
    if band < n - 1:
        indirect.append(w[..., band + 1].min() - E.max())
    return dict(C=C, T=T, sigF=sigF, gap=min(gaps), indirect=min(indirect),
                width=E.max() - E.min(), Wtot=w.max() - w.min())


# ---------------------------------------------------------------- two-body amplitudes
def pair_tables(N1, N2, kx, ky, u, terms):
    Nk = N1 * N2
    n1 = np.arange(Nk) // N2
    n2 = np.arange(Nk) % N2
    add = ((n1[:, None] + n1[None, :]) % N1) * N2 + (n2[:, None] + n2[None, :]) % N2
    # W[k1,k2,k3,k4] built per pair momentum to keep memory small
    Fs = []
    for (a, b, d, V) in terms:
        ph = np.exp(-1j * ((kx[None, :] - kx[:, None]) * d[0] + (ky[None, :] - ky[:, None]) * d[1]))
        F = np.conj(u[:, a])[:, None] * u[:, a][None, :] * ph      # F[k1,k4]
        G = np.conj(u[:, b])[:, None] * u[:, b][None, :]           # G[k2,k3]
        Fs.append((V / Nk, F, G))
    pair_i, pair_j, start = [], [], [0]
    Ms = []
    pairidx = -np.ones((Nk, Nk), dtype=np.int64)
    for K in range(Nk):
        ii, jj = np.where((add == K) & (np.arange(Nk)[:, None] < np.arange(Nk)[None, :]))
        npair = len(ii)
        pairidx[ii, jj] = np.arange(npair)
        A1, A2 = ii[:, None], jj[:, None]   # creation pair (1<2)
        B3, B4 = ii[None, :], jj[None, :]   # annihilation pair (3<4)
        M = np.zeros((npair, npair), dtype=complex)
        for (c, F, G) in Fs:
            Wf = lambda p1, p2, p3, p4: c * F[p1, p4] * G[p2, p3]
            M += Wf(A1, A2, B3, B4) - Wf(A2, A1, B3, B4) - Wf(A1, A2, B4, B3) + Wf(A2, A1, B4, B3)
        Ms.append(M.ravel())
        pair_i.append(ii); pair_j.append(jj)
        start.append(start[-1] + npair)
    moff = np.zeros(Nk + 1, dtype=np.int64)
    for K in range(Nk):
        moff[K + 1] = moff[K] + len(Ms[K])
    return (add.astype(np.int64), np.concatenate(pair_i).astype(np.int64),
            np.concatenate(pair_j).astype(np.int64), np.array(start, dtype=np.int64),
            np.concatenate(Ms), moff, pairidx)


# ---------------------------------------------------------------- basis
@nb.njit(cache=True)
def _popcount(x):
    c = 0
    while x:
        x &= x - 1
        c += 1
    return c


@nb.njit(cache=True)
def _sector_of(s, Nk, N1, N2):
    a = 0
    b = 0
    for i in range(Nk):
        if (s >> i) & 1:
            a += i // N2
            b += i % N2
    return (a % N1) * N2 + (b % N2)


@nb.njit(cache=True)
def build_basis(Nk, Np, N1, N2, target):
    """All Np-particle bitstrings on Nk orbitals in momentum sector `target`, sorted."""
    count = 0
    s = (1 << Np) - 1
    lim = 1 << Nk
    while s < lim:
        if _sector_of(s, Nk, N1, N2) == target:
            count += 1
        c = s & -s
        r = s + c
        s = (((r ^ s) >> 2) // c) | r
    out = np.empty(count, dtype=np.int64)
    count = 0
    s = (1 << Np) - 1
    while s < lim:
        if _sector_of(s, Nk, N1, N2) == target:
            out[count] = s
            count += 1
        c = s & -s
        r = s + c
        s = (((r ^ s) >> 2) // c) | r
    return out


@nb.njit(cache=True)
def _find(basis, s):
    lo = 0
    hi = len(basis) - 1
    while lo <= hi:
        mid = (lo + hi) >> 1
        if basis[mid] == s:
            return mid
        if basis[mid] < s:
            lo = mid + 1
        else:
            hi = mid - 1
    return -1


@nb.njit(parallel=True, cache=True)
def matvec(x, basis, Nk, add, pair_i, pair_j, start, M, moff, pairidx, Ek):
    n = len(basis)
    y = np.zeros(n, dtype=np.complex128)
    for idx in nb.prange(n):
        s = basis[idx]
        acc = 0j
        diag = 0.0
        for i in range(Nk):
            if (s >> i) & 1:
                diag += Ek[i]
        acc += diag * x[idx]
        for k3 in range(Nk):
            if not (s >> k3) & 1:
                continue
            for k4 in range(k3 + 1, Nk):
                if not (s >> k4) & 1:
                    continue
                K = add[k3, k4]
                pin = pairidx[k3, k4]
                # g_3 g_4 : remove k4 first, then k3
                sg = _popcount(s & ((1 << k4) - 1))
                s1 = s ^ (1 << k4)
                sg += _popcount(s1 & ((1 << k3) - 1))
                s2 = s1 ^ (1 << k3)
                npair = start[K + 1] - start[K]
                for p in range(npair):
                    k1 = pair_i[start[K] + p]
                    k2 = pair_j[start[K] + p]
                    if (s2 >> k1) & 1 or (s2 >> k2) & 1:
                        continue
                    sg2 = sg + _popcount(s2 & ((1 << k2) - 1))
                    s3 = s2 | (1 << k2)
                    sg2 += _popcount(s3 & ((1 << k1) - 1))
                    s4 = s3 | (1 << k1)
                    j = _find(basis, s4)
                    amp = M[moff[K] + p * npair + pin]   # <s4|H|s>
                    if sg2 & 1:
                        amp = -amp
                    acc += np.conj(amp) * x[j]           # H[idx,j] = conj(H[j,idx])
        y[idx] = acc
    return y


class Projected:
    def __init__(self, hfun, band, N1, N2, terms, th=(0.0, 0.0), disp=0.0):
        self.N1, self.N2, self.Nk = N1, N2, N1 * N2
        kx, ky, E, u = band_on_mesh(hfun, band, N1, N2, th)
        self.E, self.u = E, u
        self.Ek = disp * (E - E.mean())
        self.tab = pair_tables(N1, N2, kx, ky, u, terms)

    def sector(self, Np, K, nev=6):
        basis = build_basis(self.Nk, Np, self.N1, self.N2, K)
        n = len(basis)
        add, pi, pj, st, M, moff, pidx = self.tab
        mv = lambda x: matvec(np.ascontiguousarray(x, dtype=np.complex128).ravel(), basis, self.Nk,
                              add, pi, pj, st, M, moff, pidx, self.Ek)
        if n <= 1500:
            Hd = np.zeros((n, n), dtype=complex)
            for i in range(n):
                e = np.zeros(n, dtype=complex); e[i] = 1
                Hd[:, i] = mv(e)
            herm = np.abs(Hd - Hd.conj().T).max()
            assert herm < 1e-10, herm
            w, v = np.linalg.eigh(Hd)
            return w[:nev], v[:, :nev], basis
        op = LinearOperator((n, n), matvec=mv, dtype=np.complex128)
        w, v = eigsh(op, k=nev, which="SA", tol=1e-10, ncv=max(40, 4 * nev))
        o = np.argsort(w)
        return w[o], v[:, o], basis

    def spectrum(self, Np, nev=6, sectors=None):
        out = {}
        for K in (range(self.Nk) if sectors is None else sectors):
            w, _, _ = self.sector(Np, K, nev)
            out[K] = w
        return out


def summarize(spec, N2, ndeg=3):
    """Lowest ndeg levels overall, their sectors, spread and gap to the next level."""
    lv = sorted((e, K) for K, w in spec.items() for e in w)
    gs = lv[:ndeg]
    spread = gs[-1][0] - gs[0][0]
    gap = lv[ndeg][0] - gs[-1][0]
    secs = [(K // N2, K % N2) for _, K in gs]
    return dict(E0=gs[0][0], spread=spread, gap=gap, sectors=secs)


# ---------------------------------------------------------------- particle entanglement spectrum
def pes(proj, Np, NA, states):
    """states: list of (K, vector, basis). Returns dict KA -> eigenvalues xi = -log(lambda)."""
    Nk, N1, N2 = proj.Nk, proj.N1, proj.N2
    res = {}
    for KA in range(Nk):
        A = build_basis(Nk, NA, N1, N2, KA)
        rho = np.zeros((len(A), len(A)), dtype=complex)
        for (K, v, basis) in states:
            ka1, ka2 = KA // N2, KA % N2
            KB = ((K // N2 - ka1) % N1) * N2 + (K % N2 - ka2) % N2
            B = build_basis(Nk, Np - NA, N1, N2, KB)
            Psi = _psi(A, B, basis, np.ascontiguousarray(v), Nk)
            rho += Psi @ Psi.conj().T
        rho /= len(states)
        lam = np.linalg.eigvalsh(rho)
        res[KA] = lam
    tot = sum(l.sum() for l in res.values())
    return {K: -np.log(np.maximum(l / tot, 1e-300)) for K, l in res.items()}


@nb.njit(cache=True)
def _psi(A, B, basis, v, Nk):
    Psi = np.zeros((len(A), len(B)), dtype=np.complex128)
    for i in range(len(A)):
        a = A[i]
        for j in range(len(B)):
            b = B[j]
            if a & b:
                continue
            idx = _find(basis, a | b)
            if idx < 0:
                continue
            # sign of ordering A-particles before B-particles
            sg = 0
            for k in range(Nk):
                if (b >> k) & 1:
                    sg += _popcount(a >> (k + 1))
            Psi[i, j] = -v[idx] if (sg & 1) else v[idx]
    return Psi


def laughlin_count(Nk, n):
    from math import comb
    return Nk * comb(Nk - 2 * n - 1, n - 1) // n
