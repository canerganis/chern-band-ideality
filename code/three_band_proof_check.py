"""Numerical checks for proof_three_band.md. CPU only, each mode well under two minutes.

H = [[m, 0, -conj q], [0, -m, rho], [-q, rho, -kap m]],
q = sin kx + i sin ky, m = mu (2 - cos kx - cos ky).

Modes (python three_band_proof_check.py MODE):
  algebra  exact identities of Sections 2 and 3 at random points (target 1e-10)
  gap      Theorem 1 and Proposition 2 on grids that contain k = 0 and the zeros of q
  chern    Chern number two ways and the orientation of T
  near     Lemma 8: sup |e - e_core| / rho^2 on the disc |k| <= eps0
  far      Lemma 7: e / rho^2 against |d a|^2 + |d b|^2 at fixed k
  limit    Theorem 3: T / rho^2 against c(mu, kap), graded quadrature, node doubling
  conc     Lemma 9: energy in the disc |k| < 2 rho against 8 pi / 5
  bounds   Lemma 8: every intermediate inequality with the constants of the proof

None of this is part of a proof.
"""
import sys
import numpy as np

rng = np.random.default_rng(7)


# ---------------------------------------------------------------- model

def parts(kx, ky, mu):
    sx, sy, cx, cy = np.sin(kx), np.sin(ky), np.cos(kx), np.cos(ky)
    q = sx + 1j * sy
    m = mu * (2 - cx - cy)
    gam = (cx + cy) / 2          # d_zbar conj(q)
    chi = (cx - cy) / 2          # d_zbar q
    return q, m, gam, chi, sx, sy, cx, cy


def ham(kx, ky, rho, mu, kap):
    q, m, *_ = parts(kx, ky, mu)
    H = np.zeros(np.shape(kx) + (3, 3), complex)
    H[..., 0, 0] = m
    H[..., 1, 1] = -m
    H[..., 2, 2] = -kap * m
    H[..., 0, 2] = -np.conj(q)
    H[..., 2, 0] = -q
    H[..., 1, 2] = rho
    H[..., 2, 1] = rho
    return H


def dham(kx, ky, mu, kap):
    """d_x H and d_y H."""
    q, m, gam, chi, sx, sy, cx, cy = parts(kx, ky, mu)
    Hx = np.zeros(np.shape(kx) + (3, 3), complex)
    Hy = np.zeros(np.shape(kx) + (3, 3), complex)
    Hx[..., 0, 0] = mu * sx
    Hx[..., 1, 1] = -mu * sx
    Hx[..., 2, 2] = -kap * mu * sx
    Hx[..., 0, 2] = -cx
    Hx[..., 2, 0] = -cx
    Hy[..., 0, 0] = mu * sy
    Hy[..., 1, 1] = -mu * sy
    Hy[..., 2, 2] = -kap * mu * sy
    Hy[..., 0, 2] = 1j * cy      # -d_y conj(q)
    Hy[..., 2, 0] = -1j * cy     # -d_y q
    return Hx, Hy


def dens_pert(kx, ky, rho, mu, kap):
    """e_zbar and e_z of the middle band from first order perturbation theory:
    Q d psi = sum_{n != 2} psi_n <psi_n| dH |psi_2> / (E_2 - E_n).
    Independent of the closed form of Section 3."""
    w, v = np.linalg.eigh(ham(kx, ky, rho, mu, kap))
    Hx, Hy = dham(kx, ky, mu, kap)
    out = []
    for dH in ((Hx + 1j * Hy) / 2, (Hx - 1j * Hy) / 2):
        col = np.einsum("...ij,...j->...i", dH, v[..., :, 1])
        e = 0.0
        for n in (0, 2):
            amp = np.einsum("...i,...i->...", v[..., :, n].conj(), col)
            e = e + abs(amp) ** 2 / (w[..., n] - w[..., 1]) ** 2
        out.append(e)
    return out[0], out[1], w


def dens_closed(kx, ky, rho, mu, kap, E):
    """e_zbar from the chart U = (1, N/(rho conj q), (m - E)/conj q) of Section 5,
    derivatives by implicit differentiation of (E + m) N = rho^2 (m - E)."""
    q, m, gam, chi, *_ = parts(kx, ky, mu)
    qb = np.conj(q)
    N = abs(q) ** 2 + (m - E) * (E + kap * m)
    dm = mu * q / 2
    dq2 = qb * chi + q * gam
    NE = (1 - kap) * m - 2 * E
    GE = N + (E + m) * NE + rho ** 2
    Gk = dm * N + (E + m) * (dq2 + dm * (E + kap * m) + (m - E) * kap * dm) - rho ** 2 * dm
    dE = -Gk / GE
    dN = dq2 + (dm - dE) * (E + kap * m) + (m - E) * (dE + kap * dm)
    U2 = N / (rho * qb)
    U3 = (m - E) / qb
    dU2 = dN / (rho * qb) - N * gam / (rho * qb ** 2)
    dU3 = (dm - dE) / qb - (m - E) * gam / qb ** 2
    num = abs(dU2) ** 2 + abs(dU3) ** 2 + abs(U2 * dU3 - U3 * dU2) ** 2
    return num / (1 + abs(U2) ** 2 + abs(U3) ** 2) ** 2


def e_core(kx, ky, rho, mu):
    k2 = kx ** 2 + ky ** 2
    return mu ** 2 * rho ** 6 * k2 ** 2 / (rho ** 2 + k2) ** 5


def rho1(mu, kap):
    ck = (1 + np.sqrt(1 + 8 / (kap - 1))) / 4
    return 2 * mu / ((kap + 3) * mu ** 2 + ck)


def far_density(kx, ky, mu, kap):
    """|d_zbar a|^2 + |d_zbar b|^2, a = conj q / D0, b = 2 m / D0."""
    q, m, gam, chi, *_ = parts(kx, ky, mu)
    qb = np.conj(q)
    D0 = abs(q) ** 2 + 2 * (kap - 1) * m ** 2
    dD0 = qb * chi + q * gam + 2 * (kap - 1) * m * mu * q
    da = gam / D0 - qb * dD0 / D0 ** 2
    db = mu * q / D0 - 2 * m * dD0 / D0 ** 2
    return abs(da) ** 2 + abs(db) ** 2


# ---------------------------------------------------------------- quadrature

def gl(a, b, panels, order):
    x, w = np.polynomial.legendre.leggauss(order)
    edges = np.linspace(a, b, panels + 1)
    h = (edges[1:] - edges[:-1]) / 2
    c = (edges[1:] + edges[:-1]) / 2
    return (c[:, None] + h[:, None] * x[None, :]).ravel(), (h[:, None] * w[None, :]).ravel()


def torus_integral(f, scale, pu=24, ps=6, order=10):
    """int over [-pi, pi]^2 of f(kx, ky). Four triangles k = r (1, s) rotated,
    r = scale * sinh(u): the grid is graded at |k| ~ scale around k = 0."""
    u, wu = gl(0.0, np.arcsinh(np.pi / scale), pu, order)
    s, ws = gl(-1.0, 1.0, ps, order)
    r = scale * np.sinh(u)
    jac = r * scale * np.cosh(u)
    R, S = np.meshgrid(r, s, indexing="ij")
    Wt = (wu * jac)[:, None] * ws[None, :]
    tot = 0.0
    for kx, ky in ((R, R * S), (-R, -R * S), (R * S, R), (-R * S, -R)):
        tot = tot + (f(kx, ky) * Wt).sum()
    return tot


# ---------------------------------------------------------------- modes

def mode_algebra():
    n = 20000
    mu = rng.uniform(0.1, 2.0, n)
    kap = rng.uniform(1.05, 8.0, n)
    rho = rho1(mu, kap) * rng.uniform(0.001, 1.0, n)
    kx = rng.uniform(-np.pi, np.pi, n)
    ky = rng.uniform(-np.pi, np.pi, n)
    # a third of the points close to k = 0, at the scale of rho
    sel = np.arange(n) % 3 == 0
    kx[sel] = rho[sel] * rng.normal(0, 2, sel.sum())
    ky[sel] = rho[sel] * rng.normal(0, 2, sel.sum())
    q, m, gam, chi, *_ = parts(kx, ky, mu)
    H = ham(kx, ky, rho, mu, kap)
    w = np.linalg.eigvalsh(H)
    E1, E, E3 = w[:, 0], w[:, 1], w[:, 2]
    sc = abs(w).max(axis=1)
    print("points", n)
    print("1. interlacing E1 <= -m <= E2 <= m <= E3, worst violation:",
          max((E1 + m).max(), (-m - E).max(), (E - m).max(), (m - E3).max()))
    N = abs(q) ** 2 + (m - E) * (E + kap * m)
    print("2. characteristic equation (E+m) N - rho^2 (m-E), all three roots, max relative residual:",
          max((abs((w[:, j] + m) * (abs(q) ** 2 + (m - w[:, j]) * (w[:, j] + kap * m))
                   - rho ** 2 * (m - w[:, j])) / sc ** 3).max() for j in range(3)))
    V = np.stack([rho * np.conj(q), N.astype(complex), (rho * (m - E)).astype(complex)], axis=1)
    res = np.einsum("nij,nj->ni", H, V) - E[:, None] * V
    print("3. eigenvector V = (rho conj q, N, rho (m-E)): max |(H-E)V| / (|V| scale):",
          (np.linalg.norm(res, axis=1) / (np.linalg.norm(V, axis=1) * sc)).max(),
          " min N/|q|^2 - 1:", (N / abs(q) ** 2 - 1).min())
    S = np.sqrt(((1 + kap) * m / 2) ** 2 + abs(q) ** 2)
    gp = (3 - kap) * m / 2 + S
    gm = (kap - 3) * m / 2 + S
    D0 = abs(q) ** 2 + 2 * (kap - 1) * m ** 2
    print("4. g+ g- = D0, max relative error:", (abs(gp * gm - D0) / D0).max())

    def F(s):
        return np.linalg.det(s[:, None, None] * np.eye(3) - (H + m[:, None, None] * np.eye(3))).real
    t1 = abs(F(rho) - rho * ((kap - 1) * m * rho - D0))
    t2 = abs(F(-rho) - rho * ((kap - 1) * m * rho + D0))
    t3 = abs(F(rho + 2 * m) - ((kap + 3) * m * rho ** 2 + 2 * (kap + 1) * m ** 2 * rho
                               - (rho + 2 * m) * abs(q) ** 2))
    print("5. F(rho), F(-rho), F(rho+2m) formulas, max relative error:",
          (t1 / sc ** 3).max(), (t2 / sc ** 3).max(), (t3 / sc ** 3).max())
    lhs = abs(q) ** 2 - m * (2 * mu - m) / mu ** 2
    print("6. |q|^2 >= m (2 mu - m)/mu^2, min of the difference:", lhs.min())
    y = N + rho ** 2
    t = rho ** 2 / y
    ok = m > 1e-9
    print("7. t = (E+m)/(2m) = rho^2/(N+rho^2), max error:",
          abs((E[ok] + m[ok]) / (2 * m[ok]) - t[ok]).max(),
          "  y identity (Y1), max relative error:",
          (abs(y - rho ** 2 - abs(q) ** 2 - 2 * m ** 2 * (1 - t) * (kap - 1 + 2 * t)) / y).max())
    ez, _, _ = dens_pert(kx, ky, rho, mu, kap)
    ec = dens_closed(kx, ky, rho, mu, kap, E)
    print("8. e_zbar: closed form against perturbation formula, max relative error:",
          (abs(ez - ec) / (abs(ez) + 1e-300)).max(), " (median", np.median(abs(ez - ec) / (abs(ez) + 1e-300)), ")")
    lam = -(1 + kap) * m / 2 + np.sqrt(((kap - 1) * m / 2) ** 2 + rho ** 2)
    print("9. E2 <= top eigenvalue of the (e2,e3) block <= -m + rho^2/((kap-1) m):",
          (E - lam).max(), (lam[ok] + m[ok] - rho[ok] ** 2 / ((kap - 1) * m[ok])).max())


def mode_gap():
    L = 720
    k = 2 * np.pi * np.arange(L) / L          # contains 0 and pi exactly
    kx, ky = np.meshgrid(k, k, indexing="ij")
    cases = [(0.3, 4.0), (1.0, 2.0), (0.05, 1.05), (3.0, 1.2), (0.5, 2.9), (2.0, 8.0), (0.15, 30.0)]
    print("mu    kap    rho/rho1  rho       D/rho-1    argmin   2nd/rho  minE3'/rho-1  maxE1'/rho+1 "
          "width/rho^2  sup b    ind-(rho-width)")
    for mu, kap in cases:
        q, m, *_ = parts(kx, ky, mu)
        D0 = abs(q) ** 2 + 2 * (kap - 1) * m ** 2
        with np.errstate(invalid="ignore", divide="ignore"):
            b = np.where(D0 > 0, 2 * m / D0, mu)
        for f in (1.0, 0.3, 0.03, 3.0):
            rho = f * rho1(mu, kap)
            w = np.linalg.eigvalsh(ham(kx, ky, rho, mu, kap))
            g = np.minimum(w[..., 1] - w[..., 0], w[..., 2] - w[..., 1])
            i = np.unravel_index(g.argmin(), g.shape)
            g2 = np.partition(g.ravel(), 1)[1]
            sp = w + m[..., None]
            width = sp[..., 1].max() - sp[..., 1].min()
            ind = min(sp[..., 2].min() - sp[..., 1].max(), sp[..., 1].min() - sp[..., 0].max())
            print(f"{mu:<5} {kap:<6} {f:<9} {rho:<9.5f} {g.min()/rho-1:+.2e} {str(i):<8} {g2/rho:<8.4f} "
                  f"{sp[...,2].min()/rho-1:+.2e}     {sp[...,0].max()/rho+1:+.2e}    "
                  f"{width/rho**2:<11.5f} {b.max():<8.5f} {ind-(rho-width):+.2e}")
    print("rows with rho/rho1 = 3 are outside the range of Theorem 1 and are shown to see whether rho1 is sharp")


def mode_chern():
    for mu, kap, rho in ((0.3, 4.0, 0.2), (1.0, 2.0, 0.15), (0.5, 1.3, 0.1)):
        L = 600
        k = 2 * np.pi * np.arange(L) / L
        kx, ky = np.meshgrid(k, k, indexing="ij")
        w, v = np.linalg.eigh(ham(kx, ky, rho, mu, kap))
        U = v[..., :, 1]
        ox = np.einsum("xyi,xyi->xy", U.conj(), np.roll(U, -1, 0))
        oy = np.einsum("xyi,xyi->xy", U.conj(), np.roll(U, -1, 1))
        Fl = np.angle(ox * np.roll(oy, -1, 0) * np.roll(ox, -1, 1).conj() * oy.conj())
        C_code = Fl.sum() / (2 * np.pi)

        def fz(a, b):
            return dens_pert(a, b, rho, mu, kap)[0]

        def fzz(a, b):
            return dens_pert(a, b, rho, mu, kap)[1]
        Izb = torus_integral(fz, rho)
        Iz = torus_integral(fzz, rho)
        # winding of the first component rho*conj(q) of V around k = 0
        th = np.linspace(0, 2 * np.pi, 2001)
        qq = np.sin(0.05 * np.cos(th)) - 1j * np.sin(0.05 * np.sin(th))
        wind = np.unwrap(np.angle(qq))
        wind = (wind[-1] - wind[0]) / (2 * np.pi)
        print(f"mu={mu} kap={kap} rho={rho}: plaquette C (three_band.py convention) = {C_code:+.4f}, "
              f"C in (N2) = (1/pi) int (e_zbar - e_z) = {(Izb - Iz)/np.pi:+.6f}, "
              f"winding of conj q = {wind:+.3f}")
        print(f"    T = (2/pi) int e_zbar = {2/np.pi*Izb:.6e},  (1/2pi) int tr g - 1 = {(Iz + Izb)/np.pi - 1:.6e}")


def mode_near():
    print("sup over 0 < |k| <= eps0 of |e_zbar - e_core| / rho^2 (Lemma 8 says: bounded as rho -> 0)")
    rr = np.concatenate([np.logspace(-4, 0, 500)])
    th = np.linspace(0, 2 * np.pi, 97)[:-1]
    for mu, kap in ((0.3, 4.0), (1.0, 2.0), (2.0, 1.2)):
        for eps0 in (0.3, 1.0):
            row = []
            for rho in (0.1, 0.03, 0.01, 0.003, 0.001, 0.0003):
                # radii from 1e-3 rho up to eps0, log spaced, plus the core scale
                r = np.unique(np.concatenate([rho * np.logspace(-3, 3, 400), eps0 * rr]))
                r = r[r <= eps0]
                R, T = np.meshgrid(r, th, indexing="ij")
                kx, ky = R * np.cos(T), R * np.sin(T)
                ez, _, w = dens_pert(kx, ky, rho, mu, kap)
                row.append((abs(ez - e_core(kx, ky, rho, mu)) / rho ** 2).max())
            print(f"mu={mu} kap={kap} eps0={eps0}: " + "  ".join(f"{x:.4f}" for x in row))
    print("columns: rho = 0.1, 0.03, 0.01, 0.003, 0.001, 0.0003")


def mode_far():
    pts = [(0.4, 0.2), (1.0, -2.0), (np.pi, 0.0), (np.pi, np.pi), (0.1, 0.05), (2.5, 3.0)]
    for mu, kap in ((0.3, 4.0), (1.0, 2.0)):
        print(f"mu={mu} kap={kap}: e_zbar/rho^2 at fixed k for rho = 1e-1, 1e-2, 1e-3, 1e-4 | limit |da|^2+|db|^2")
        for kx, ky in pts:
            a = np.array(kx)
            b = np.array(ky)
            vals = [float(dens_pert(a, b, rho, mu, kap)[0]) / rho ** 2 for rho in (1e-1, 1e-2, 1e-3, 1e-4)]
            print(f"  k=({kx:.3f},{ky:.3f}): " + "  ".join(f"{x:.8f}" for x in vals)
                  + f" | {float(far_density(a, b, mu, kap)):.8f}")


def coeff(mu, kap, pu=24, ps=6):
    far = torus_integral(lambda a, b: far_density(a, b, mu, kap), 0.3, pu, ps)
    return 2 / np.pi * far + mu ** 2 / 6


def width0(mu, kap, L=720):
    k = 2 * np.pi * np.arange(L) / L
    kx, ky = np.meshgrid(k, k, indexing="ij")
    w = np.linalg.eigvalsh(ham(kx, ky, 0.0, mu, kap))
    return w.max() - w.min()


def mode_limit():
    for mu, kap in ((0.3, 4.0), (1.0, 2.0)):
        c1, c2 = coeff(mu, kap, 24, 6), coeff(mu, kap, 48, 12)
        W0 = width0(mu, kap)
        print(f"mu={mu} kap={kap}: c = {c2:.10f} (coarser nodes: {c1:.10f}), W0 = {W0:.5f}, c W0^2 = {c2*W0**2:.4f}")
        print("  rho       T/rho^2 (fine)   T/rho^2 (coarse)  c - T/rho^2    (c-T/rho^2)/rho^2  (c-T/rho^2)/(rho^2 log(1/rho))")
        rhos = (0.2, 0.1, 0.07, 0.05, 0.035, 0.02, 0.01, 0.005, 0.002, 0.001, 0.0005)
        dd = []
        for rho in rhos:
            f = lambda a, b: dens_pert(a, b, rho, mu, kap)[0]
            T1 = 2 / np.pi * torus_integral(f, rho, 24, 6)
            T2 = 2 / np.pi * torus_integral(f, rho, 48, 12)
            d = c2 - T2 / rho ** 2
            dd.append(d / rho ** 2)
            print(f"  {rho:<9} {T2/rho**2:.10f}     {T1/rho**2:.10f}      {d:+.3e}     {d/rho**2:+.4f}"
                  f"            {d/(rho**2*np.log(1/rho)):+.4f}")
        # fit (c - T/rho^2)/rho^2 = A log(1/rho) + B on the five smallest rho
        lr = np.log(1 / np.array(rhos[-5:]))
        A, B = np.polyfit(lr, np.array(dd[-5:]), 1)
        res = np.array(dd[-5:]) - (A * lr + B)
        print(f"  fit on rho = {rhos[-5:]}: A = {A:.4f}, B = {B:.4f}, largest residual {abs(res).max():.1e}")


def mode_conc():
    print("energy int_{|k| < 2 rho} tr g d^2k, limit 8 pi / 5 =", 8 * np.pi / 5, " (needs >= pi)")
    x, wx = gl(0.0, 2.0, 12, 10)
    th = np.linspace(0, 2 * np.pi, 257)[:-1]
    X, T = np.meshgrid(x, th, indexing="ij")
    for mu, kap in ((0.3, 4.0), (1.0, 2.0)):
        row = []
        for rho in (0.2, 0.1, 0.03, 0.01, 0.001):
            kx, ky = rho * X * np.cos(T), rho * X * np.sin(T)
            ezb, ez, _ = dens_pert(kx, ky, rho, mu, kap)
            trg = 2 * (ezb + ez)
            row.append((trg * (rho ** 2 * X * wx[:, None])).sum() * (2 * np.pi / len(th)))
        print(f"mu={mu} kap={kap}: " + "  ".join(f"{v:.5f}" for v in row) + "   (rho = 0.2, 0.1, 0.03, 0.01, 0.001)")


def mode_bounds():
    """Every intermediate inequality (B1) to (B11) and the final one of Lemma 8,
    as the ratio left side / right side (must be <= 1), with the constants of the proof."""
    n = 400000
    mu = rng.uniform(0.05, 3.0, n)
    kap = 1 + 10 ** rng.uniform(-2, 1.2, n)
    rho = rho1(mu, kap) * 10 ** rng.uniform(-3, 0, n)
    c1 = (kap + 1) * mu ** 2
    c6 = 1 / 3 + 2 * c1
    c7 = c6 + 1.5 * mu ** 2
    eps0 = np.minimum(1.0, (2 * c7) ** -0.5)
    # |k| >= 2e-3: below that the ratios compare quantities of relative size |k|^2
    # with double precision rounding and say nothing
    lam = np.minimum(eps0, np.maximum(2e-3, rho * 10 ** rng.uniform(-2, 4, n)))
    lam = np.where(rng.uniform(size=n) < 0.3, eps0 * rng.uniform(0.01, 1, n), lam)
    th = rng.uniform(0, 2 * np.pi, n)
    kx, ky = lam * np.cos(th), lam * np.sin(th)
    q, m, gam, chi, *_ = parts(kx, ky, mu)
    qb = np.conj(q)
    E = np.linalg.eigvalsh(ham(kx, ky, rho, mu, kap))[:, 1]
    N = abs(q) ** 2 + (m - E) * (E + kap * m)
    y = N + rho ** 2
    t = rho ** 2 / y
    dm = mu * q / 2
    dq2 = qb * chi + q * gam
    NE = (1 - kap) * m - 2 * E
    GE = N + (E + m) * NE + rho ** 2
    Gk = dm * N + (E + m) * (dq2 + dm * (E + kap * m) + (m - E) * kap * dm) - rho ** 2 * dm
    dE = -Gk / GE
    dy = dq2 + (dm - dE) * (E + kap * m) + (m - E) * (dE + kap * dm)
    U2 = N / (rho * qb)
    U3 = (m - E) / qb
    dU2 = dy / (rho * qb) - N * gam / (rho * qb ** 2)
    dU3 = (dm - dE) / qb - (m - E) * gam / qb ** 2
    X = lam ** 2 / rho ** 2
    M0 = mu * rho ** 2 * lam ** 2 / (rho ** 2 + lam ** 2) ** 2
    M = 2 * m * t * gam * q / (qb * y)
    r3 = dU3 - M
    c2 = 0.25 + 6 * c1
    c3 = mu / 2 + 1.5 * mu * (0.25 + 5 * c1)
    c4 = 2 + c1
    c5 = (1 + c4) * mu / 4
    c8 = 2 * c5 * c3 + c3 ** 2 + c4 * (2 + c4) * mu ** 2 / 16
    c9 = 1.25 * (c3 + mu * c2)
    c10 = 2.5 * c5 * c9 + c9 ** 2 + c6 * c5 ** 2 + c4 * (2 + c4) * mu ** 2 / 16
    c11 = c2 ** 2 + c8 + c10
    C0 = 4 * c11 + 0.625 * c7 * mu ** 2
    Delta = 1 + abs(U2) ** 2 + abs(U3) ** 2
    Num = abs(dU2) ** 2 + abs(dU3) ** 2 + abs(U2 * dU3 - U3 * dU2) ** 2
    ecore = M0 ** 2 / (1 + X)
    e = Num / Delta ** 2
    ez = dens_pert(kx, ky, rho, mu, kap)[0]
    tests = {
        "(B5) y upper": y / ((rho ** 2 + lam ** 2) * (1 + c1 * lam ** 2 / 2)),
        "(B5) y lower": (rho ** 2 + lam ** 2) * (1 - lam ** 2 / 3) / y,
        "(B6) |dy - d|q|^2| <= 4 c1 lam^3": abs(dy - dq2) / (4 * c1 * lam ** 3),
        "(B7) |dU2| <= c2 lam^2/rho": abs(dU2) * rho / (c2 * lam ** 2),
        "(B8) |r3| <= c3 lam^2": abs(r3) / (c3 * lam ** 2),
        "(B9) ||M| - M0| <= c4 lam^2 M0": abs(abs(M) - M0) / (c4 * lam ** 2 * M0),
        "(B10) ||U2|^2 - X| <= c6 lam^2 X": abs(abs(U2) ** 2 - X) / (c6 * lam ** 2 * X),
        "|U3| <= (5/4) mu lam": abs(U3) / (1.25 * mu * lam),
        "|Delta - (1+X)| <= c7 lam^2 (1+X)": abs(Delta - 1 - X) / (c7 * lam ** 2 * (1 + X)),
        "(b) ||dU3|^2 - M0^2| <= c8 lam^2": abs(abs(dU3) ** 2 - M0 ** 2) / (c8 * lam ** 2),
        "(c) <= c10 X lam^2": abs(abs(U2 * dU3 - U3 * dU2) ** 2 - X * M0 ** 2) / (c10 * X * lam ** 2),
        "|Num - Num0| <= c11 rho^2 (1+X)^2": abs(Num - M0 ** 2 * (1 + X)) / (c11 * rho ** 2 * (1 + X) ** 2),
        "Lemma 8: |e - e_core| <= C0 rho^2 (chart)": abs(e - ecore) / (C0 * rho ** 2),
        "Lemma 8: |e - e_core| <= C0 rho^2 (perturbation formula)": abs(ez - ecore) / (C0 * rho ** 2),
    }
    print("points", n, " largest ratio left/right (the proof needs <= 1):")
    for name, v in tests.items():
        print(f"  {name:<58} {np.nanmax(v):.4f}")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "algebra"
    {"algebra": mode_algebra, "gap": mode_gap, "chern": mode_chern, "near": mode_near,
     "far": mode_far, "limit": mode_limit, "conc": mode_conc, "bounds": mode_bounds}[mode]()
