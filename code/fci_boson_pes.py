"""Particle entanglement spectrum of the boson ground state pair (nu = 1/2, on-site U).

usage: python fci_boson_pes.py model N1 N2 Np NA param
  model = two (param rho), checker (param ignored), trivial (param rho)
The ground space is the ndeg = 2 lowest levels over all sectors. rho_A = Tr_B of the equal mixture.
Laughlin counting (generalised Pauli rule, at most 1 boson in 2 consecutive orbitals) on Nk orbitals:
  Nk/NA * binom(Nk - NA - 1, NA - 1).
Prints the sorted entanglement energies around that count and the gap there.
"""
import sys
from math import comb
import numpy as np
import numba as nb
from scipy.sparse.linalg import LinearOperator, eigsh
import fci_ed as F
import fci_boson as B

nb.set_num_threads(6)
model, N1, N2, Np, NA = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
par = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
Nk = N1 * N2
if model == "two":
    hf, band, terms = (lambda kx, ky: F.h_two(kx, ky, par)), 0, B.onsite_terms(2, 1.0)
elif model == "trivial":
    hf, band, terms = (lambda kx, ky: F.h_two(kx, ky, par, mu=-par ** 2 / 2)), 0, B.onsite_terms(2, 1.0)
else:
    hf, band, terms = (lambda kx, ky: F.h_checker(kx, ky, t3=-1 / (2 + 2 * F.SQ2))), 1, [(0, 0, (0, 0), 0.5), (1, 1, (0, 0), 0.5)]
P = B.Projected(hf, band, N1, N2, terms)
add, pi_, pj_, st, M, moff, pidx = P.tab

states = []
for K in range(Nk):
    basis = B.build_basis(Nk, Np, N1, N2, K)
    n = len(basis)
    mv = lambda x: B.matvec(np.ascontiguousarray(x, dtype=np.complex128).ravel(), basis, Nk, add, pi_, pj_, st, M, moff, pidx)
    w, v = eigsh(LinearOperator((n, n), matvec=mv, dtype=np.complex128), k=3, which="SA", tol=1e-10, ncv=40)
    o = np.argsort(w)
    for i in o:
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
def psi_matrix(A, Bb, basis, v, Nk):
    Psi = np.zeros((len(A), len(Bb)), dtype=np.complex128)
    oa = np.zeros(Nk, dtype=np.int64); ob = np.zeros(Nk, dtype=np.int64); oc = np.zeros(Nk, dtype=np.int64)
    for i in range(len(A)):
        B.decode(A[i], Nk, oa)
        for j in range(len(Bb)):
            B.decode(Bb[j], Nk, ob)
            f = 1.0
            for k in range(Nk):
                oc[k] = oa[k] + ob[k]
                f *= binom(oc[k], oa[k])
            idx = F._find(basis, B.encode(oc, Nk))
            if idx >= 0:
                Psi[i, j] = v[idx] * np.sqrt(f)
    return Psi


xi = []
norm = comb(Np, NA)
for KA in range(Nk):
    A = B.build_basis(Nk, NA, N1, N2, KA)
    rho = np.zeros((len(A), len(A)), dtype=complex)
    for (e, K, v, basis) in ground:
        KB = ((K // N2 - KA // N2) % N1) * N2 + (K % N2 - KA % N2) % N2
        Bb = B.build_basis(Nk, Np - NA, N1, N2, KB)
        Psi = psi_matrix(A, Bb, basis, np.ascontiguousarray(v), Nk)
        rho += Psi @ Psi.conj().T / norm
    lam = np.linalg.eigvalsh(rho / len(ground))
    xi += list(-np.log(np.maximum(lam, 1e-300)))
xi = np.sort(np.array(xi))
tot = np.exp(-xi).sum()
cnt = Nk * comb(Nk - NA - 1, NA - 1) // NA
print(f"{model} {par} {N1}x{N2} N={Np} NA={NA}: trace={tot:.6f} total levels={len(xi)} Laughlin count={cnt}")
print(f"  xi[{cnt-3}..{cnt+2}] = " + " ".join(f"{x:.3f}" for x in xi[cnt - 3:cnt + 3]))
print(f"  entanglement gap at the Laughlin count: {xi[cnt] - xi[cnt-1]:.3f}")
gaps = np.diff(xi[:min(len(xi), 3 * cnt)])
j = int(np.argmax(gaps))
print(f"  largest gap among the first {len(gaps)+1} levels: {gaps[j]:.3f} after level {j+1}")
