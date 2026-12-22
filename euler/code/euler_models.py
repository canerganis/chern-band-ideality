"""Published three-band REAL (C2T / PT) tight-binding models with Euler class.

All H_* return a real symmetric 3x3 numpy array. k = s1*b1 + s2*b2.
Transcribed from the papers; equation numbers in comments.
No basis change was needed: every model below is already real symmetric as published.

Euler-class convention in these papers: chi = 2 * deg(n3) for orientable models
(n3 = eigenvector of the single isolated band). chi = 1 only for the kagome meron model
(Jiang et al.), where u1 covers half a sphere per rhombus BZ (n(k) double-periodic).
"""
import numpy as np

# ---------------------------------------------------------------------------
# Model 1. Unal, Bouhon, Slager, PRL 125, 053601 (2020), arXiv:2005.03033
# Appendix B, Eqs. (B1)-(B2). Square lattice a=1, a1=x, a2=y. chi (xi) = 2, deg(n3)=1.
# Gell-Mann expansion H = sum_j h_j lambda_j (A4); orbital basis (A,B,C) (B2).
# Not flat. Isolated band: determined by the check at the bottom (see __main__).
# ---------------------------------------------------------------------------
B1_b1 = np.array([2 * np.pi, 0.0])
B1_b2 = np.array([0.0, 2 * np.pi])
UNAL_PARAMS = {"paper_B1": dict(ta=0.35, tb=0.46, tc=0.69)}


def H_unal(kx, ky, ta=0.35, tb=0.46, tc=0.69):
    h3 = -ta * (np.cos(kx) - np.cos(ky))                                   # (B1)
    h8 = ta * np.sqrt(3) / 2 * (2 * (np.cos(kx) + np.cos(ky))
                                - 3 * (np.cos(2 * kx) + np.cos(2 * ky)))   # (B1)
    h1 = tb * np.sin(kx) * np.sin(ky)                                      # (B1)
    h4 = tc * np.sin(2 * kx)                                               # (B1)
    h6 = tc * np.sin(2 * ky)                                               # (B1)
    hAA = h3 + h8 / np.sqrt(3)                                             # (B2)
    hBB = -h3 + h8 / np.sqrt(3)
    hCC = -2 * h8 / np.sqrt(3)
    return np.array([[hAA, h1, h4],
                     [h1, hBB, h6],
                     [h4, h6, hCC]])


# ---------------------------------------------------------------------------
# Model 2. Bouhon and Slager, arXiv:2203.16741 (v2), Sec. III A.
# Eqs. (32), (33) h^A=(a,b,c), (35a)/(35b) H_deg = h h^T, (40) H^[2] = H_deg + delta*Lambda3,
# (43) H^[4]. Square lattice, k1=kx, k2=ky, lambda=1.
# chi_I = 2 (deg 1) for (m,t1,t2,delta)=(1,1,0,1/4); chi_I = 4 (deg 2) for (1/2,0,-3/2,1/4).
# Lower two bands E1<=E2 are split by delta*Lambda3 (nodes between them), band 3 isolated
# (E3 = |h|^2 > 0 at delta=0; gap condition |delta|<1/2 for the chi=2 set, |delta|<3/7 for chi=4).
# ---------------------------------------------------------------------------
B2_b1 = np.array([2 * np.pi, 0.0])
B2_b2 = np.array([0.0, 2 * np.pi])
BOUHON_SLAGER_PARAMS = {
    "chi2_Fig2a": dict(m=1.0, t1=1.0, t2=0.0, delta=0.25, lam=1.0),   # Eq. (40), Fig. 2(a)
    "chi4_Fig2b": dict(m=0.5, t1=0.0, t2=-1.5, delta=0.25, lam=1.0),  # Eq. (43), Fig. 2(b)
}
_L3 = np.diag([1.0, -1.0, 0.0])  # Gell-Mann Lambda_3 (30)


def H_bouhon_slager(kx, ky, m=1.0, t1=1.0, t2=0.0, delta=0.25, lam=1.0):
    a = lam * np.sin(kx)                                                       # (32)
    b = lam * np.sin(ky)                                                       # (32)
    c = m - t1 * (np.cos(kx) + np.cos(ky)) - t2 * np.cos(kx + ky)              # (32)
    h = np.array([a, b, c])                                                    # h^A (33)
    return np.outer(h, h) + delta * _L3                                        # (35a),(40),(43)


# ---------------------------------------------------------------------------
# Model 3. Jiang, Bouhon, Wu, Kong, Lin, Slager, Jiang, Sci. Bull. 69, 1653 (2024),
# arXiv:2205.03429 v2, Supplemental Material Sec. A, Eqs. (S-1),(S-2),(S-5)-(S-8).
# KAGOME, hexagonal lattice, kept as in the paper:
#   a1 = a(3/2, sqrt3/2), a2 = a(-3/2, sqrt3/2), a=1; sites r_A=a1/2, r_B=a2/2, r_C=-(a1+a2)/2.
#   k = k1 b1 + k2 b2, paper BZ: (k1,k2) in [-0.5,0.5]^2 (rhombus). The matrix (S-5) is NOT
#   periodic under k1->k1+1 (cos(pi k) terms), only gauge-equivalent (diag sign), so use
#   s in [-0.5,0.5) for the paper's gauge; the spectrum is periodic either way.
# chi = 1 (odd, meron), isolated band = LOWEST band (gap I between band 1 and bands 2,3).
# Params: eps_A=eps_B=eps_C=0, t=t'=-1, t''=-0.8 (Fig. 1d). Semimetal (no gap) at t''=0 (Fig. 1c).
# S-5 was read from the PDF text layer (row-by-row); matrix is symmetric by construction.
# ---------------------------------------------------------------------------
_a = 1.0
_a1 = _a * np.array([1.5, np.sqrt(3) / 2])
_a2 = _a * np.array([-1.5, np.sqrt(3) / 2])
_A = np.array([_a1, _a2])
_B = 2 * np.pi * np.linalg.inv(_A).T      # rows: b1, b2 with a_i . b_j = 2 pi delta_ij
B3_b1, B3_b2 = _B[0], _B[1]
JIANG_PARAMS = {
    "gapped_Fig1d": dict(t=-1.0, tp=-1.0, tpp=-0.8, eps=(0.0, 0.0, 0.0)),
    "semimetal_Fig1c": dict(t=-1.0, tp=-1.0, tpp=0.0, eps=(0.0, 0.0, 0.0)),
}


def H_jiang_kagome_k12(k1, k2, t=-1.0, tp=-1.0, tpp=-0.8, eps=(0.0, 0.0, 0.0)):
    pi = np.pi
    c1, c2, c3 = np.cos(pi * k2), np.cos(pi * k1), np.cos(pi * (k1 + k2))                   # (S-6)
    d1, d2, d3 = np.cos(pi * (2 * k1 + k2)), np.cos(pi * (k1 - k2)), np.cos(pi * (k1 + 2 * k2))  # (S-7)
    e1, e2, e3 = np.cos(2 * pi * k1), np.cos(2 * pi * k2), np.cos(2 * pi * (k1 + k2))       # (S-8)
    AB = t * c2 + tp * d2
    AC = t * c1 + tp * d1
    BC = t * c3 + tp * d3
    return 2 * np.array([[eps[0] + tpp * e1, AB, AC],
                         [AB, eps[1] + tpp * e2, BC],
                         [AC, BC, eps[2] + tpp * e3]])                                      # (S-5)


def H_jiang_kagome(kx, ky, **kw):
    k = np.array([kx, ky])
    k1, k2 = k @ _a1 / (2 * np.pi), k @ _a2 / (2 * np.pi)
    return H_jiang_kagome_k12(k1, k2, **kw)


# ---------------------------------------------------------------------------
# Bonus (exact, flat). Zhao et al. (trapped ion), arXiv:2201.09234, Eqs. (1),(2); same form in
# Jankowski et al. arXiv:2311.07545 SM Eqs. (31),(32) (px=py=1, components permuted) and
# Unal et al. (A2). H = 2 n n^T - I, n = (m - cos kx - cos ky, sin kx, sin ky)/N.
# chi = 2, deg(n)=1 for 0<|m|<2 (paper uses m=1; m=3 trivial). Gap = 2 exactly (flat). Isolated: top band.
# Not finite-range hopping (normalisation N); use Model 2 with delta=0 for the finite-range analogue.
# ---------------------------------------------------------------------------
B4_b1 = np.array([2 * np.pi, 0.0])
B4_b2 = np.array([0.0, 2 * np.pi])
FLAT_PARAMS = {"topological_m1": dict(m=1.0), "trivial_m3": dict(m=3.0)}


def H_flat_euler(kx, ky, m=1.0):
    n = np.array([m - np.cos(kx) - np.cos(ky), np.sin(kx), np.sin(ky)])
    n = n / np.linalg.norm(n)
    return 2 * np.outer(n, n) - np.eye(3)


MODELS = {
    "unal": dict(H=H_unal, b1=B1_b1, b2=B1_b2, params=UNAL_PARAMS, s0=0.0),
    "bouhon_slager": dict(H=H_bouhon_slager, b1=B2_b1, b2=B2_b2, params=BOUHON_SLAGER_PARAMS, s0=0.0),
    "jiang_kagome": dict(H=H_jiang_kagome, b1=B3_b1, b2=B3_b2, params=JIANG_PARAMS, s0=-0.5),
    "flat_euler": dict(H=H_flat_euler, b1=B4_b1, b2=B4_b2, params=FLAT_PARAMS, s0=0.0),
}


if __name__ == "__main__":
    N = 60
    for name, M in MODELS.items():
        for pname, p in M["params"].items():
            g12 = np.inf; g23 = np.inf; sym = 0.0
            for i in range(N):
                for j in range(N):
                    s1 = M["s0"] + i / N
                    s2 = M["s0"] + j / N
                    k = s1 * M["b1"] + s2 * M["b2"]
                    H = M["H"](k[0], k[1], **p)
                    sym = max(sym, np.abs(H - H.T).max(), np.abs(np.imag(H)).max())
                    e = np.linalg.eigvalsh(H)
                    g12 = min(g12, e[1] - e[0])
                    g23 = min(g23, e[2] - e[1])
            print(f"{name:14s} {pname:16s} asym/imag={sym:.1e}  min gap(E2-E1)={g12:.4f}  min gap(E3-E2)={g23:.4f}")
