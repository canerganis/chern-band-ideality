"""Displaced-orbital reduced constant from the exact integral of exact_J_A.py.

    J(A, b)/pi = j0(A) + j1(A) b + j2(A) b^2,   L(A) = arctan(h)/h,  h = sqrt(2A-1)
    kappa_disp(A) = (P/pi)(J_min(A) - 1) = 4A (j0 - j1^2/(4 j2)) - 4A/pi        (A >= 1/2, P = 4A)

1. cross-check of the closed form against the least-squares J_min of kappa_disp.py
2. A*, b*, kappa_disp to 40 digits; stationarity equation; shape of kappa_disp(A)
3. search for an algebraic or simple closed form of A* and kappa_disp (PSLQ)
4. one fully explicit instance: h = 5/9 (A = 53/81), b = 5/16
5. the (s1, s2) directions of the three-parameter p family at A*: grid dependent (log divergence)
6. Weierstrass zeta check
7. same-site by-product on the family p_A

Usage: python kappa_disp_exact.py      (writes out_kappa_disp_exact.txt)
"""
import math

import mpmath as mp
import numpy as np
import sympy as sp

mp.mp.dps = 60


def Lfun(A):
    h2 = 2 * A - 1
    if h2 == 0:
        return mp.mpf(1)
    if h2 > 0:
        h = mp.sqrt(h2)
        return mp.atan(h) / h
    h = mp.sqrt(-h2)
    return mp.atanh(h) / h


def js(A):
    A = mp.mpf(A)
    if abs(2 * A - 1) < mp.mpf(10) ** -12:      # removable singularity: values of exact_J.py
        return mp.mpf(23) / 40, -mp.mpf(22) / 15, mp.mpf(32) / 15
    L, d = Lfun(A), (2 * A - 1) ** 2
    j0 = ((20 * A**4 - 24 * A**3 + 9 * A**2 - 2 * A + 2) / (12 * A) - 2 * A * (A - 1) ** 2 * L) / d
    j1 = (2 * (4 * A**3 - 7 * A**2 + 3 * A - 1) / (3 * A) - 4 * A * (A - 1) * L) / d
    j2 = (2 * (3 * A**2 - 2 * A + 1) / (3 * A) + 4 * A * (A - 1) * L) / d
    return j0, j1, j2


def jmin(A):
    j0, j1, j2 = js(A)
    return j0 - j1**2 / (4 * j2)


def kappa_disp(A):
    A = mp.mpf(A)
    return mp.mpf(max(2, 4 * A)) * (jmin(A) - 1 / mp.pi)


def stationarity_symbolic():
    """d/dA [A j_min(A)] as a rational function of (A, L), using L' = (1/(2A) - L)/(2A-1)."""
    A, L = sp.symbols("A L")
    d = (2 * A - 1) ** 2
    j0 = ((20 * A**4 - 24 * A**3 + 9 * A**2 - 2 * A + 2) / (12 * A) - 2 * A * (A - 1) ** 2 * L) / d
    j1 = (2 * (4 * A**3 - 7 * A**2 + 3 * A - 1) / (3 * A) - 4 * A * (A - 1) * L) / d
    j2 = (2 * (3 * A**2 - 2 * A + 1) / (3 * A) + 4 * A * (A - 1) * L) / d
    F = sp.cancel(sp.together(A * (j0 - j1**2 / (4 * j2))))
    Lp = (1 / (2 * A) - L) / (2 * A - 1)
    Phi = sp.cancel(sp.together(sp.diff(F, A) + sp.diff(F, L) * Lp))
    return A, L, F, Phi


if __name__ == "__main__":
    out = open("out_kappa_disp_exact.txt", "w")

    def say(*a):
        s = " ".join(str(z) for z in a)
        print(s, flush=True)
        out.write(s + "\n")

    say("[1] closed form vs least squares over all nine complex harmonics (kappa_disp.Jmin, Richardson 384/768)")
    import kappa_disp as K
    for A in (0.3, 0.45, 0.55, 0.6546932706, 0.8, 1.0, 1.5):
        J1, J2 = K.Jmin(A, 384), K.Jmin(A, 768)
        say(f"  A={A}: closed form J_min = {mp.nstr(mp.pi * jmin(A), 13)}, least squares = {J2 + (J2 - J1) / 3:.12f}")

    say("\n[2] minimiser")
    As = mp.findroot(lambda A: mp.diff(kappa_disp, A), mp.mpf("0.6547"))
    j0, j1, j2 = js(As)
    bs = -j1 / (2 * j2)
    kd = kappa_disp(As)
    say("  A*            =", mp.nstr(As, 40))
    say("  b*            =", mp.nstr(bs, 40))
    say("  L(A*)         =", mp.nstr(Lfun(As), 40))
    say("  J* - 1        =", mp.nstr(mp.pi * jmin(As) - 1, 40))
    say("  kappa_disp    =", mp.nstr(kd, 40))
    say("  sqrt(8A*)/pi  =", mp.nstr(mp.sqrt(8 * As) / mp.pi, 40))
    say("  second derivative of kappa_disp at A*:", mp.nstr(mp.diff(kappa_disp, As, 2), 12))
    A, L, F, Phi = stationarity_symbolic()
    num, den = sp.fraction(Phi)
    say("  stationarity: Phi(A, L) = 1/pi with Phi = N/D,")
    say("    N =", sp.factor(num))
    say("    D =", sp.factor(den))
    val = sp.lambdify((A, L), Phi, "mpmath")(As, Lfun(As))
    say("    check: Phi(A*, L*) * pi - 1 =", mp.nstr(val * mp.pi - 1, 5))
    say("  degree of N, D in L:", sp.Poly(num, L).degree(), sp.Poly(den, L).degree())
    say("  shape of kappa_disp(A): (A, kappa_disp)")
    say("   ", ", ".join(f"({a:.2f}, {float(kappa_disp(a)):.6f})" for a in
                         (0.2, 0.3, 0.4, 0.5, 0.55, 0.6, 0.65, 0.7, 0.8, 1.0, 1.5, 3.0)))
    grid = [mp.mpf(a) / 1000 for a in range(150, 5000, 5)]
    vals = [kappa_disp(a) for a in grid]
    i = min(range(len(vals)), key=lambda t: vals[t])
    nmin = sum(1 for t in range(1, len(vals) - 1) if vals[t] < vals[t - 1] and vals[t] < vals[t + 1])
    say(f"  scan A in [0.15, 5): grid minimum at A = {float(grid[i]):.3f}, number of local minima on the grid = {nmin}")
    say("  same-site check: 4A j_min at A = 1/2 =", mp.nstr(2 * jmin(mp.mpf(1) / 2), 15), "(31/48 =", mp.nstr(mp.mpf(31) / 48, 15), ")")

    say("\n[3] closed-form search (negative results are evidence only)")
    say("  A* root of an integer polynomial, degree <= 10, |coeff| <= 10^4:", mp.findpoly(As, 10, maxcoeff=10**4, tol=mp.mpf(10) ** -45))
    say("  kappa_disp, same search:", mp.findpoly(kd, 10, maxcoeff=10**4, tol=mp.mpf(10) ** -45))
    hs = mp.sqrt(2 * As - 1)
    for name, basis in (("A* in span{1, pi, 1/pi, pi^2, log 2, sqrt 2, sqrt 3}", [As, 1, mp.pi, 1 / mp.pi, mp.pi**2, mp.log(2), mp.sqrt(2), mp.sqrt(3)]),
                        ("h* in span{1, pi, 1/pi, pi^2, log 2, sqrt 2, sqrt 3}", [hs, 1, mp.pi, 1 / mp.pi, mp.pi**2, mp.log(2), mp.sqrt(2), mp.sqrt(3)]),
                        ("arctan(h*) in span{1, pi, 1/pi}", [mp.atan(hs), 1, mp.pi, 1 / mp.pi]),
                        ("kappa_disp in span{1, pi, 1/pi, pi^2, 1/pi^2, log 2, sqrt 2}", [kd, 1, mp.pi, 1 / mp.pi, mp.pi**2, 1 / mp.pi**2, mp.log(2), mp.sqrt(2)])):
        say(f"  PSLQ {name}:", mp.pslq(basis, maxcoeff=10**5, maxsteps=10**5))

    say("\n[4] explicit instance h = 5/9, A = 53/81, b = 5/16 (exact)")
    Aq, bq, hq = sp.Rational(53, 81), sp.Rational(5, 16), sp.Rational(5, 9)
    Lq = sp.atan(hq) / hq
    dq = (2 * Aq - 1) ** 2
    q0 = ((20 * Aq**4 - 24 * Aq**3 + 9 * Aq**2 - 2 * Aq + 2) / (12 * Aq) - 2 * Aq * (Aq - 1) ** 2 * Lq) / dq
    q1 = (2 * (4 * Aq**3 - 7 * Aq**2 + 3 * Aq - 1) / (3 * Aq) - 4 * Aq * (Aq - 1) * Lq) / dq
    q2 = (2 * (3 * Aq**2 - 2 * Aq + 1) / (3 * Aq) + 4 * Aq * (Aq - 1) * Lq) / dq
    Jq = sp.nsimplify(sp.expand(q0 + q1 * bq + q2 * bq**2))
    say("  J/pi =", Jq)
    bound = sp.expand(4 * Aq * Jq) - 4 * Aq / sp.pi
    say("  (P/pi)(J-1) = 4A J/pi - 4A/pi =", bound)
    say("  numerically:", sp.N(bound, 25), " (kappa_disp =", mp.nstr(kd, 20), ")")

    say("\n[5] (s1, s2) directions of the three-parameter p family at A* (kappa_disp_scan.kappa)")
    say("    Lemma 2 of disp_theory.md: J = +infinity for s != 0, so the grid value must grow like log(grid)")
    import kappa_disp_scan as KS
    A0, e, prev = float(As), 0.04, None
    for Lg in (192, 384, 768):
        S = KS.setup(Lg)
        k0, kp, km = KS.kappa((A0, 0.0, 0.0), S), KS.kappa((A0, e, 0.0), S), KS.kappa((A0, -e, 0.0), S)
        h11 = (kp - 2 * k0 + km) / e**2
        say(f"  grid {Lg}: kappa(A*, 0, 0) = {k0:.9f}, d/ds1 = {(kp - km) / (2 * e):.1e}, d2/ds1^2 = {h11:.4f}"
            + (f", increase {h11 - prev:.4f}" if prev is not None else ""))
        prev = h11
    say(f"  predicted increase per doubling of the grid: 4 A* ln 2 = {4 * A0 * math.log(2):.4f}")

    say("\n[6] Weierstrass zeta of the lattice 2 pi Z + 2 pi i Z: zeta(pi) should be 1/4 (remark in section 2)")
    for Nn in (100, 200, 400):
        m = np.arange(-Nn, Nn + 1)
        om = 2 * math.pi * (m[:, None] + 1j * m[None, :])
        om[Nn, Nn] = np.inf                       # drop omega = 0
        z = math.pi
        say(f"  square truncation N = {Nn}: zeta(pi) = {(1 / z + (1 / (z - om)).sum()).real:.10f}")

    say("\n[7] same-site by-product: kappa_same(A) = max(2, 4A) * J_min(A)/pi on the family p_A (closed form)")
    ks = lambda a: mp.mpf(max(2, 4 * a)) * jmin(a)
    say("   ", ", ".join(f"({a:.2f}, {float(ks(mp.mpf(a))):.6f})" for a in (0.2, 0.3, 0.4, 0.45, 0.49, 0.5, 0.51, 0.55, 0.6, 0.8, 1.5)))
    vals = [ks(a) for a in grid]
    i = min(range(len(vals)), key=lambda t: vals[t])
    say(f"  scan A in [0.15, 5): minimum at A = {float(grid[i]):.3f}, value {float(vals[i]):.9f} (31/48 = {31 / 48:.9f})")
    sl = lambda fn, a0: (fn(a0 + mp.mpf("1e-6")) - fn(a0)) / mp.mpf("1e-6")
    say("  one-sided slopes d kappa_same/dA at A = 1/2: left (P = 2)", mp.nstr(sl(lambda a: 2 * jmin(a), mp.mpf("0.499999")), 8),
        ", right (P = 4A)", mp.nstr(sl(lambda a: 4 * a * jmin(a), mp.mpf("0.5")), 8))
    out.close()
