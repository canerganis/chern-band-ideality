"""Particle entanglement spectrum of the two lowest states of the unprojected model (fci_boson_full.py).

usage: python fci_boson_full_pes.py two|trivial N1 N2 Np NA rho U
Both models get the range-1 scalar h0 that flattens the lower band. Modes are (k, orbital), so the total
number of levels is larger than in the projected case; the Laughlin count is still Nk/NA * binom(Nk-NA-1, NA-1).
"""
import sys
from math import comb
import numpy as np
import numba as nb
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh
import fci_ed as F
import fci_boson as B
import fci_boson_full as FB

model, N1, N2, Np, NA = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rho, U = float(sys.argv[6]), float(sys.argv[7])
Nk = N1 * N2
mu = None if model == "two" else -rho ** 2 / 2
hf0 = lambda kx, ky: F.h_two(kx, ky, rho, mu=mu)
bs, c = FB.best_h0(hf0, 0)
hf = lambda kx, ky: hf0(kx, ky) + sum(ci * np.cos(m * kx + n * ky) for (m, n), ci in zip(bs, c)) * np.eye(2)
kx, ky = F.mesh(N1, N2)
Hk = np.array([hf(kx[i], ky[i]) for i in range(Nk)])
P = FB.Full(Hk, N1, N2)
Nm, norb = P.Nm, P.norb

states = []
for K in range(Nk):
    basis = FB.build_basis(Nm, norb, Np, N1, N2, K)
    n = len(basis)
    e = np.empty(0, dtype=np.int64); ev = np.empty(0, dtype=np.complex128)
    nz = FB.count_or_fill(basis, Nm, norb, Nk, P.add, P.Hk, U, e, e, ev, False)
    rows = np.empty(nz, dtype=np.int64); cols = np.empty(nz, dtype=np.int64); vals = np.empty(nz, dtype=np.complex128)
    FB.count_or_fill(basis, Nm, norb, Nk, P.add, P.Hk, U, rows, cols, vals, True)
    H = csr_matrix((vals, (rows, cols)), shape=(n, n))
    w, v = eigsh(H, k=2, which="SA", tol=1e-11, ncv=40)
    for i in np.argsort(w):
        states.append((w[i], K, v[:, i].copy(), basis))
states.sort(key=lambda s: s[0])
print("lowest levels:", " ".join(f"({K//N2},{K%N2}){e:.5f}" for e, K, _, _ in states[:5]), flush=True)
ground = states[:2]


@nb.njit(cache=True)
def binom(n, k):
    r = 1.0
    for i in range(k):
        r = r * (n - i) / (i + 1)
    return r


@nb.njit(cache=True)
def psi_matrix(A, Bb, basis, v, Nm):
    Psi = np.zeros((len(A), len(Bb)), dtype=np.complex128)
    oa = np.zeros(Nm, dtype=np.int64); ob = np.zeros(Nm, dtype=np.int64); oc = np.zeros(Nm, dtype=np.int64)
    for i in range(len(A)):
        B.decode(A[i], Nm, oa)
        for j in range(len(Bb)):
            B.decode(Bb[j], Nm, ob)
            f = 1.0
            for k in range(Nm):
                oc[k] = oa[k] + ob[k]
                f *= binom(oc[k], oa[k])
            idx = F._find(basis, B.encode(oc, Nm))
            if idx >= 0:
                Psi[i, j] = v[idx] * np.sqrt(f)
    return Psi


xi = []
norm = comb(Np, NA)
for KA in range(Nk):
    A = FB.build_basis(Nm, norb, NA, N1, N2, KA)
    rhoA = np.zeros((len(A), len(A)), dtype=complex)
    for (e, K, v, basis) in ground:
        KB = ((K // N2 - KA // N2) % N1) * N2 + (K % N2 - KA % N2) % N2
        Bb = FB.build_basis(Nm, norb, Np - NA, N1, N2, KB)
        Psi = psi_matrix(A, Bb, basis, np.ascontiguousarray(v), Nm)
        rhoA += Psi @ Psi.conj().T / norm
    lam = np.linalg.eigvalsh(rhoA / len(ground))
    xi += list(-np.log(np.maximum(lam, 1e-300)))
xi = np.sort(np.array(xi))
cnt = Nk * comb(Nk - NA - 1, NA - 1) // NA
print(f"{model} rho={rho} U={U} {N1}x{N2} N={Np} NA={NA}: trace={np.exp(-xi).sum():.6f} total levels={len(xi)} Laughlin count={cnt}")
print(f"  xi[{cnt-3}..{cnt+2}] = " + " ".join(f"{x:.3f}" for x in xi[cnt - 3:cnt + 3]))
print(f"  entanglement gap at the Laughlin count: {xi[cnt] - xi[cnt-1]:.3f}")
gaps = np.diff(xi[:6 * cnt])
order = np.argsort(gaps)[::-1][:3]
print("  three largest gaps among the first", 6 * cnt, "levels:", " ".join(f"{gaps[j]:.3f} after {j+1}" for j in order))
