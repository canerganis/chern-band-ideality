"""Numerical checks for proof_extremal.md.

Modes
  pencil   Lemma G on the affine pencil L_Delta of proof_nband.md Section 6.3.
  lemma    Lemma G_m (m = 2, 3) on random models (N = 2, 3, 4, d = 1, 2, no Chern filter)
           and on perturbed near-ideal members of family A, and the superharmonicity
           bound of its Step 1 (discrete Laplacian of phi <= 2 d^2 W).
  family   Three band lattice family A with the level repulsion mechanism of
           proof_nband.md Section 6.3 (intermediate band at Delta above the bubble):
           T, r, T/r, and the terms of Lemma G on the bubble circle.
  conv     Grid convergence of T for three rows of the family A table (L/2 and L).

Geometry of the lowest band from analytic derivatives (sum over states), periodic
trapezoid rule, which converges faster than any power once the bubble is resolved.
CPU only, each mode well under two minutes, two threads.
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")
import sys
import math
import numpy as np
from scipy.optimize import minimize

TAU = 2 * math.pi


# ---------------------------------------------------------------- generic model
class Model:
    """H(k) = sum_R c_R exp(i k.R), |Rx|, |Ry| <= d, c_{-R} = c_R^dagger."""

    def __init__(self, cs, Rs):
        self.cs, self.Rs = cs, Rs  # lists of matrices and integer vectors (full set)
        self.N = cs[0].shape[0]

    def H(self, kx, ky, der=False):
        kx, ky = np.asarray(kx, float), np.asarray(ky, float)
        sh = kx.shape + (self.N, self.N)
        H = np.zeros(sh, complex)
        Hx = np.zeros(sh, complex) if der else None
        Hy = np.zeros(sh, complex) if der else None
        Hxx = np.zeros(sh, complex) if der else None
        Hyy = np.zeros(sh, complex) if der else None
        for c, (rx, ry) in zip(self.cs, self.Rs):
            ph = np.exp(1j * (kx * rx + ky * ry))[..., None, None]
            H += ph * c
            if der:
                Hx += 1j * rx * ph * c
                Hy += 1j * ry * ph * c
                Hxx += -(rx * rx) * ph * c
                Hyy += -(ry * ry) * ph * c
        if der:
            return H, Hx, Hy, Hxx, Hyy
        return H


class Sum:
    def __init__(self, a, b, s):
        self.a, self.b, self.s, self.N = a, b, s, a.N

    def H(self, kx, ky, der=False):
        x, y = self.a.H(kx, ky, der), self.b.H(kx, ky, der)
        if der:
            return tuple(p + self.s * q for p, q in zip(x, y))
        return x + self.s * y


def random_model(N, d, rng, decay=0.6):
    Rs, cs = [], []
    half = [(rx, ry) for rx in range(-d, d + 1) for ry in range(-d, d + 1)
            if (rx, ry) > (0, 0)]
    c0 = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
    c0 = (c0 + c0.conj().T) / 2
    Rs.append((0, 0)); cs.append(c0)
    for R in half:
        s = decay ** (abs(R[0]) + abs(R[1]) - 1)
        c = s * (rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))) / 2
        Rs.append(R); cs.append(c)
        Rs.append((-R[0], -R[1])); cs.append(c.conj().T)
    return Model(cs, Rs)


# ---------------------------------------------------------------- family of Section 6.3
class Family:
    """H = [[-eps + al m, v zb, 0], [v z, eps + mu m, g zb], [0, g z, Del + be m]],
    z = sin kx + i sin ky, zb = conj(z), m = 2 - cos kx - cos ky (range d = 1)."""

    def __init__(self, eps, al, mu, v, g, Del, be):
        self.p = (eps, al, mu, v, g, Del, be)
        self.N = 3

    def H(self, kx, ky, der=False):
        eps, al, mu, v, g, Del, be = self.p
        kx, ky = np.asarray(kx, float), np.asarray(ky, float)
        z = np.sin(kx) + 1j * np.sin(ky)
        m = 2 - np.cos(kx) - np.cos(ky)
        sh = kx.shape + (3, 3)
        H = np.zeros(sh, complex)
        H[..., 0, 0] = -eps + al * m
        H[..., 1, 1] = eps + mu * m
        H[..., 2, 2] = Del + be * m
        H[..., 0, 1] = v * np.conj(z); H[..., 1, 0] = v * z
        H[..., 1, 2] = g * np.conj(z); H[..., 2, 1] = g * z
        if not der:
            return H
        out = []
        for (dz, dm) in [((np.cos(kx) + 0j), np.sin(kx)), ((1j * np.cos(ky)), np.sin(ky))]:
            X = np.zeros(sh, complex)
            X[..., 0, 0] = al * dm
            X[..., 1, 1] = mu * dm
            X[..., 2, 2] = be * dm
            X[..., 0, 1] = v * np.conj(dz); X[..., 1, 0] = v * dz
            X[..., 1, 2] = g * np.conj(dz); X[..., 2, 1] = g * dz
            out.append(X)
        # second derivatives: d2 z/dkx2 = -sin kx, d2 m/dkx2 = cos kx
        for (d2z, d2m) in [(-np.sin(kx) + 0j, np.cos(kx)), (-1j * np.sin(ky), np.cos(ky))]:
            X = np.zeros(sh, complex)
            X[..., 0, 0] = al * d2m
            X[..., 1, 1] = mu * d2m
            X[..., 2, 2] = be * d2m
            X[..., 0, 1] = v * np.conj(d2z); X[..., 1, 0] = v * d2z
            X[..., 1, 2] = g * np.conj(d2z); X[..., 2, 1] = g * d2z
            out.append(X)
        return (H,) + tuple(out)


# ---------------------------------------------------------------- band geometry
def grid(L):
    k = TAU * np.arange(L) / L - math.pi
    return np.meshgrid(k, k, indexing="ij")


def geometry(model, L):
    KX, KY = grid(L)
    H, Hx, Hy, _, _ = model.H(KX, KY, der=True)
    E, U = np.linalg.eigh(H)
    psi = U[..., :, 0]
    dE = E[..., 1:] - E[..., :1]
    Xx = np.einsum("...im,...ij,...j->...m", U[..., :, 1:].conj(), Hx, psi)
    Xy = np.einsum("...im,...ij,...j->...m", U[..., :, 1:].conj(), Hy, psi)
    trg = ((np.abs(Xx) ** 2 + np.abs(Xy) ** 2) / dE ** 2).sum(-1)
    F = -2 * np.imag((np.conj(Xx) * Xy) / dE ** 2).sum(-1)
    dA = (TAU / L) ** 2
    C = F.sum() * dA / TAU
    T = trg.sum() * dA / TAU - abs(round(C))
    return dict(E=E, U=U, KX=KX, KY=KY, trg=trg, C=C, T=T, L=L)


def refine_extremes(model, geo):
    """Minimum gap D (lowest band) and total width W, refined from grid by Nelder-Mead."""
    E = geo["E"]
    KX, KY = geo["KX"], geo["KY"]

    def ev(k):
        return np.linalg.eigvalsh(model.H(np.array(k[0]), np.array(k[1])))

    gap = E[..., 1] - E[..., 0]
    starts = np.argsort(gap.ravel())[:4]
    D = gap.min()
    for s in starts:
        k0 = [KX.ravel()[s], KY.ravel()[s]]
        res = minimize(lambda k: (lambda e: e[1] - e[0])(ev(k)), k0, method="Nelder-Mead",
                       options=dict(xatol=1e-10, fatol=1e-14, maxiter=400))
        D = min(D, res.fun)
    lo = E[..., 0].min(); hi = E[..., -1].max()
    for s in np.argsort(E[..., 0].ravel())[:2]:
        k0 = [KX.ravel()[s], KY.ravel()[s]]
        lo = min(lo, minimize(lambda k: ev(k)[0], k0, method="Nelder-Mead",
                              options=dict(xatol=1e-10, fatol=1e-14, maxiter=400)).fun)
    for s in np.argsort(-E[..., -1].ravel())[:2]:
        k0 = [KX.ravel()[s], KY.ravel()[s]]
        hi = max(hi, -minimize(lambda k: -ev(k)[-1], k0, method="Nelder-Mead",
                               options=dict(xatol=1e-10, fatol=1e-14, maxiter=400)).fun)
    return D, hi - lo


def circle_data(model, e, c0, rho, n=720):
    th = TAU * np.arange(n) / n
    kx = c0[0] + rho * np.cos(th)
    ky = c0[1] + rho * np.sin(th)
    E, U = np.linalg.eigh(model.H(kx, ky))
    ov = np.einsum("...im,i->...m", U.conj(), e)  # <psi_m, e>
    t = np.abs(ov[..., 0]) ** 2
    a = ((np.clip(E - E[..., 1:2], 0, None)) * np.abs(ov) ** 2).sum(-1)
    return t, a


def point_t(model, e, c):
    E, U = np.linalg.eigh(model.H(np.array(c[0]), np.array(c[1])))
    return abs(np.vdot(U[:, 0], e)) ** 2


def gm_ratio(model, e, c, c0, D, W, d, rhos, m):
    """Largest (tau2 - tau1) D / RHS of Lemma G_m over the radii (must be <= 1).
    m = 2: theta = 1 - tau2 (needs tau2 >= 1/2, tau1 < tau2); m >= 3: theta = 1/2."""
    Ec, Uc = np.linalg.eigh(model.H(np.array(c[0]), np.array(c[1])))
    tau1 = abs(np.vdot(Uc[:, 0], e)) ** 2
    wc = Ec[m - 1] - Ec[1]
    best = None
    for rho in rhos:
        if math.hypot(c[0] - c0[0], c[1] - c0[1]) >= rho:
            continue
        th = TAU * np.arange(720) / 720
        E, U = np.linalg.eigh(model.H(c0[0] + rho * np.cos(th), c0[1] + rho * np.sin(th)))
        ov = np.abs(np.einsum("...im,i->...m", U.conj(), e)) ** 2
        t = ov[:, 0]
        tau2 = t.min()
        w = E[:, m - 1] - E[:, 1]
        am = (np.clip(E - E[:, m - 1:m], 0, None) * ov).sum(-1)
        if m == 2:
            if tau2 < 0.5 or tau1 >= tau2:
                continue
            theta = 1 - tau2
        else:
            theta = 0.5
            if not (tau1 <= 0.5 <= tau2):
                continue
        rhs = theta * wc + ((1 - t) * w + am).max() + d * d * W * rho ** 2 / 2
        ratio = (tau2 - tau1) * D / rhs
        if best is None or ratio > best:
            best = ratio
    return best


def lemma_bound(model, e, c, c0, D, W, d, rhos):
    """Best right side of Lemma G over the given radii (circle centred at c0, inner point c)."""
    tau1 = point_t(model, e, c)
    best = None
    for rho in rhos:
        if math.hypot(c[0] - c0[0], c[1] - c0[1]) >= rho:
            continue
        t, a = circle_data(model, e, c0, rho)
        tau2 = t.min()
        if tau2 < 0.5 or tau1 > 0.5:
            continue
        rhs = (a.max() + d * d * W * rho ** 2 / 2) / (tau2 - tau1)
        if best is None or rhs < best[0]:
            best = (rhs, rho, a.max(), d * d * W * rho ** 2 / 2, tau1, tau2)
    return best


# ---------------------------------------------------------------- modes
def candidates(rng):
    """Random models (no topological filter: Lemma G_m needs only an isolated lowest band),
    then random perturbations of near-ideal members of family A."""
    for (N, d) in [(2, 1), (3, 1), (4, 1), (3, 2)]:
        for _ in range(16):
            yield ("random", random_model(N, d, rng), N, d, 48 * d)
    for (eps, A, Del) in [(0.02, 0.0, 0.3), (0.02, 0.2, 0.1), (0.01, 0.3, 0.05)]:
        for sc in (0.0, 0.03):
            base = family_A(eps, A, Del, 2 * eps / math.sqrt(eps / 0.5))
            pert = random_model(3, 1, rng)
            yield ("famA", Sum(base, pert, sc * eps), 3, 1, 160)


def mode_lemma():
    rng = np.random.default_rng(11)
    stats = {}
    worst_lap = {2: -1e9, 3: -1e9}
    for (lab, mdl, N, d, L) in candidates(rng):
        KX, KY = grid(L)
        H = mdl.H(KX, KY)
        E, U = np.linalg.eigh(H)
        geo = dict(E=E, KX=KX, KY=KY)
        D, W = refine_extremes(mdl, geo)
        if D <= 1e-4 * W:
            continue
        h = TAU / L
        es = [U[i, j, :, 0].copy() for (i, j) in rng.integers(L, size=(5, 2))]
        if lab == "famA":
            es = [np.array([0, 1, 0], complex)] + es
        for e in es:
            g = np.einsum("i,...ij,j->...", e.conj(), H, e).real
            for m in (2, 3):
                if m > N:
                    continue
                # Lemma G_m, Step 1: discrete Laplacian of phi (theta = 1/2) <= 2 d^2 W
                c1, cm = 1 - 0.5 * m / (m - 1), 0.5 / (m - 1)
                phi = c1 * E[..., 0] + cm * E[..., :m].sum(-1) - g
                lap = (np.roll(phi, 1, 0) + np.roll(phi, -1, 0) + np.roll(phi, 1, 1)
                       + np.roll(phi, -1, 1) - 4 * phi) / h ** 2
                worst_lap[m] = max(worst_lap[m], lap.max() / (2 * d * d * W))
            t = np.abs(np.einsum("...i,i->...", U[..., :, 0].conj(), e)) ** 2
            j = np.unravel_index(np.argmin(t), t.shape)
            c = (KX[j], KY[j])
            rhos = (np.linspace(0.02, 1.0, 40) if lab == "famA"
                    else np.linspace(0.05, 3.0, 40))
            for m in (2, 3):
                if m > N:
                    continue
                q = gm_ratio(mdl, e, c, c, D, W, d, rhos, m)
                key = (lab, N, d, m)
                s = stats.setdefault(key, [0, 0.0])
                if q is not None:
                    s[0] += 1
                    s[1] = max(s[1], q)
    print("Lemma G_m: largest (tau2 - tau1) D / RHS over admissible circles (must be <= 1).")
    print("Circles centred at the grid minimum of t; e = lowest eigenvector at a random point")
    print("(and the background orbital e_2 for family A). No Chern number filter.")
    print(" model  N d m  circles  largest ratio")
    for k in sorted(stats):
        print("%6s %2d %d %d %7d %12.4f" % (k + tuple(stats[k])))
    for m in (2, 3):
        print("m = %d: largest discrete Laplacian of phi / (2 d^2 W) (<= 1 up to O(h^2)): %.4f"
              % (m, worst_lap[m]))

def family_A(eps, A, Del, v, al=1.0, mu=-1.0, be=1.0):
    """Fixed direct curvature (al - mu)/4 = 1/2 and band 3 dispersion be; coupling
    g = A sqrt(2 Del be), so that the band 3 admixture g|k|/(Del + be|k|^2/2) peaks at A."""
    g = A * math.sqrt(2 * Del * be)
    return Family(eps, al, mu, v, g, Del, be)


def mode_family():
    print("Level repulsion family A: band 3 at Del above band 2 at k = 0, peak admixture A.")
    print("v optimised for each row (bounded scalar search). e = orbital 2 in Lemma G.")
    print("   eps     A    Del     L     C         T          r       T/r   a/(W T)   D/RHS")
    for eps in [0.004, 0.002]:
        for Del in [0.3, 0.03]:
            for A in [0.0, 0.1, 0.3]:
                Keff = 0.5 + A * A * (1.0 if Del > 0.5 * eps / 0.5 else 0.0)
                lam = math.sqrt(eps / Keff)
                L = int(min(640, max(128, 30 / lam)))
                L += L % 2
                v0 = 2 * eps / lam
                f = lambda lv: geometry(family_A(eps, A, Del, v0 * math.exp(lv)), L)["T"]
                res = minimize(lambda x: f(x[0]), [0.0], method="Nelder-Mead",
                               options=dict(xatol=0.03, fatol=1e-9, maxiter=14))
                v = v0 * math.exp(res.x[0])
                mdl = family_A(eps, A, Del, v)
                geo = geometry(mdl, L)
                D, W = refine_extremes(mdl, geo)
                r = D / W
                e = np.array([0, 1, 0], complex)
                rhos = np.linspace(0.3 * lam, 5 * lam, 40)
                best = lemma_bound(mdl, e, (0.0, 0.0), (0.0, 0.0), D, W, 1, rhos)
                tail = ("%9.4f %8.4f" % (best[2] / (W * geo["T"]), D / best[0])
                        if best else "   no admissible circle")
                print("%7.4f %5.2f %6.3f %5d %6.3f %10.3e %9.3e %8.3f %s"
                      % (eps, A, Del, L, geo["C"], geo["T"], r, geo["T"] / r, tail))


class Pencil:
    """The affine pencil L_Delta of proof_nband.md Section 6.3 (Delta^2 H = 0)."""

    def __init__(self, Dl):
        self.Dl, self.N = Dl, 3

    def H(self, kx, ky, der=False):
        Dl = self.Dl
        kx, ky = np.asarray(kx, float), np.asarray(ky, float)
        z = kx + 1j * ky
        H = np.zeros(kx.shape + (3, 3), complex)
        H[..., 0, 0] = -1 / (2 * Dl); H[..., 1, 1] = 1 / (2 * Dl); H[..., 2, 2] = Dl
        H[..., 0, 1] = np.conj(z) / Dl; H[..., 1, 0] = z / Dl
        H[..., 1, 2] = np.conj(z); H[..., 2, 1] = z
        return H


def mode_pencil():
    print("Lemma G on the affine pencil L_Delta (Laplacian of H is 0, so the rho^2 term is absent).")
    print("e = e_2, inner point c = 0, circle |k| = rho; Dloc = min gap on the closed disc.")
    print("  Delta   rho   tau2    Dloc*Delta   max_a*Delta   Dloc*(tau2-tau1)/max_a  (<= 1)")
    e = np.array([0, 1, 0], complex)
    for Dl in [4.0, 16.0, 64.0]:
        P = Pencil(Dl)
        for rho in [1.2, 2.0, 3.0]:
            t, a = circle_data(P, e, (0.0, 0.0), rho)
            tau1 = point_t(P, e, (0.0, 0.0))
            n = 241
            x = np.linspace(-rho, rho, n)
            X, Y = np.meshgrid(x, x, indexing="ij")
            inside = X ** 2 + Y ** 2 <= rho ** 2
            Ev = np.linalg.eigvalsh(P.H(X[inside], Y[inside]))
            Dloc = (Ev[:, 1] - Ev[:, 0]).min()
            Ec = np.linalg.eigvalsh(P.H(rho * np.cos(np.linspace(0, TAU, 720)),
                                        rho * np.sin(np.linspace(0, TAU, 720))))
            Dloc = min(Dloc, (Ec[:, 1] - Ec[:, 0]).min())
            print("%7.1f %5.2f %6.3f %11.4f %12.4f %14.4f" %
                  (Dl, rho, t.min(), Dloc * Dl, a.max() * Dl, Dloc * (t.min() - tau1) / a.max()))


def mode_conv():
    """Rows of the family table: v optimised exactly as in mode family at the table grid L,
    then T recomputed at L/2 and L."""
    print("Grid convergence of T for rows of the family A table (trapezoid rule on analytic tr g)")
    for (eps, A, Del) in [(0.004, 0.0, 0.3), (0.002, 0.3, 0.03), (0.002, 0.1, 0.3)]:
        Keff = 0.5 + A * A * (1.0 if Del > 0.5 * eps / 0.5 else 0.0)
        lam = math.sqrt(eps / Keff)
        L = int(min(640, max(128, 30 / lam)))
        L += L % 2
        v0 = 2 * eps / lam
        f = lambda lv: geometry(family_A(eps, A, Del, v0 * math.exp(lv)), L)["T"]
        res = minimize(lambda x: f(x[0]), [0.0], method="Nelder-Mead",
                       options=dict(xatol=0.03, fatol=1e-9, maxiter=14))
        mdl = family_A(eps, A, Del, v0 * math.exp(res.x[0]))
        for LL in (L // 2, L):
            geo = geometry(mdl, LL)
            print("eps=%.4f A=%.1f Del=%.2f lam*L=%5.1f L=%4d  C=%.10f  T=%.10f"
                  % (eps, A, Del, lam * LL, LL, geo["C"], geo["T"]))


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "lemma"
    {"lemma": mode_lemma, "family": mode_family, "conv": mode_conv,
     "pencil": mode_pencil}[mode]()
