"""Checks on cert_kappa1.py. Not part of the proof.

(a) The polynomial forms E_I, E_II, W, Y1 against Delta_I, Delta_II from the closed forms, 50 digits,
    with L and L_3 computed by quadrature of their defining integrals.
(b) The rational enclosures of arctan, log, pi and L_3 against 50 digit values.
(c) Negative controls: two false statements must be rejected by the same bisection code.
(d) Cell logic: on random cells of B1, B2, B2p the true values of the cell variables at three points
    lie in the box built from the endpoint enclosures, and the polynomial value lies between the
    certified bounds.

Usage: python cert_kappa1_validate.py     (under a minute)
"""
from fractions import Fraction as Fr

import mpmath as mp

import cert_kappa1 as C

mp.mp.dps = 50
P = C.part_A()
mpf = lambda x: mp.mpf(x.numerator) / x.denominator
Lf = lambda t: mp.quad(lambda s: 1 / (1 + t * s * s), [0, 1])
M3 = lambda t: mp.quad(lambda s: s**6 / (1 + t * s * s), [0, 1])


def js(A):
    A = mp.mpf(A)
    t = 2 * A - 1
    L, d = Lf(t), t * t
    j0 = ((20 * A**4 - 24 * A**3 + 9 * A**2 - 2 * A + 2) / (12 * A) - 2 * A * (A - 1) ** 2 * L) / d
    j1 = (2 * (4 * A**3 - 7 * A**2 + 3 * A - 1) / (3 * A) - 4 * A * (A - 1) * L) / d
    j2 = (2 * (3 * A**2 - 2 * A + 1) / (3 * A) + 4 * A * (A - 1) * L) / d
    return j0, j1, j2, L


def ev(poly, x, y):
    return sum(mpf(c) * x**i * y**j for (i, j), c in poly.items())


print("(a) relative differences: t E_I/A^2 vs Delta_I, t E_II/A^2 vs Delta_II, A^5 W/t^4 vs Delta_II, Y1/(A t^4) vs Delta_I")
worst = 0
for A in ["0.004", "0.05", "0.2", "0.4", "0.47", "0.53", "0.7", "1.3", "4", "20", "60"]:
    j0, j1, j2, L = js(A)
    A_ = mp.mpf(A)
    t = 2 * A_ - 1
    M = M3(t)
    dI = 4 * j2 * (j0 - mp.mpf(31) / 96) - j1**2
    dII = 4 * j2 * (j0 - mp.mpf(31) / (192 * A_)) - j1**2
    d = [(t * ev(P["EI"], t, M) / A_**2 - dI) / dI, (t * ev(P["EII"], t, M) / A_**2 - dII) / dII,
         (A_**5 * ev(P["W"], 1 / A_, L) / t**4 - dII) / dII, (ev(P["Y1"], A_, A_ * L) / (A_ * t**4) - dI) / dI]
    worst = max(worst, max(abs(x) for x in d))
    print("   A =", A, " ".join(mp.nstr(x, 3) for x in d), "  Delta_I", mp.nstr(dI, 6), " Delta_II", mp.nstr(dII, 6))
print("   largest relative difference:", mp.nstr(worst, 3))

print("(b) enclosures contain the 50 digit value (True expected), with widths")
ok = True
for h in [Fr(1, 7), Fr(1, 2), Fr(3, 4), Fr(1), Fr(3, 2), Fr(2), Fr(5), Fr(8)]:
    hh = mpf(h)
    lo, hi = C.L_pos(h)
    mlo, mhi = C.M_pos(h)
    a, b = mpf(lo) <= mp.atan(hh) / hh <= mpf(hi), mpf(mlo) <= M3(hh**2) <= mpf(mhi)
    ok &= a and b
    print("   h =", h, a, mp.nstr(mpf(hi) - mpf(lo), 3), b, mp.nstr(mpf(mhi) - mpf(mlo), 3))
for g in [Fr(1, 9), Fr(1, 2), Fr(9, 10), Fr(99, 100)]:
    gg = mpf(g)
    lo, hi = C.L_neg(g)
    mlo, mhi = C.M_neg(g)
    a, b = mpf(lo) <= mp.atanh(gg) / gg <= mpf(hi), mpf(mlo) <= M3(-gg**2) <= mpf(mhi)
    ok &= a and b
    print("   g =", g, a, mp.nstr(mpf(hi) - mpf(lo), 3), b, mp.nstr(mpf(mhi) - mpf(mlo), 3))
ok &= mpf(C.PI_LO) <= mp.pi <= mpf(C.PI_HI) and mpf(C.LN2_LO) <= mp.log(2) <= mpf(C.LN2_HI)
print("   pi and ln 2 enclosed:", mpf(C.PI_LO) <= mp.pi <= mpf(C.PI_HI), mpf(C.LN2_LO) <= mp.log(2) <= mpf(C.LN2_HI))
print("   all enclosures valid:", ok)

print("(c) negative controls (both must print FAILED)")
EIIshift = dict(P["EII"])
EIIshift[(0, 0)] -= Fr(63, 100)


def test_bad(ha, hb):
    return C.bounds(EIIshift, (ha * ha, hb * hb), (C.M_pos(hb)[0], C.M_pos(ha)[1]))[0]


r1 = C.bisect("control: E_II > 0.63 on [0,1]", Fr(0), Fr(1), test_bad, maxdepth=25)
EIbad = {(i, j): (c if i % 2 == 0 else -c) for (i, j), c in P["EI"].items()}
EIbad[(0, 0)] += Fr(7, 100)


def test_bad2(ga, gb):
    return -C.bounds(EIbad, (ga * ga, gb * gb), (C.M_neg(ga)[0], C.M_neg(gb)[1]))[1]


r2 = C.bisect("control: E_I + 0.07 < 0 on [0, 0.99]", Fr(0), Fr(99, 100), test_bad2, maxdepth=25)
print("   controls rejected:", r1 is None and r2 is None)

print("(d) cell logic on random cells (points must lie in the box, values between the bounds)")
import random

random.seed(1)
EIm = C.flip_t(P["EI"])
cases = [("B1", C.box_B1, EIm, Fr(0), Fr(99, 100), lambda g: (g * g, M3(-g * g))),
         ("B2", C.box_B2, P["EII"], Fr(0), Fr(1), lambda h: (h * h, M3(h * h))),
         ("B2p", C.box_B2p, P["W"], Fr(1), Fr(8), lambda h: (2 / (1 + h * h), Lf(h * h)))]
allok = True
tol = mp.mpf(10) ** -40
for name, box, poly, lo, hi, point in cases:
    nbad = ncell = 0
    for _ in range(300):
        a = lo + (hi - lo) * Fr(random.randrange(0, 10**6), 10**6)
        w = (hi - lo) * Fr(random.randrange(1, 10**4), 10**4) * Fr(1, random.choice([1, 10, 100, 1000]))
        b = min(a + w, hi)
        if b <= a:
            continue
        ncell += 1
        xr, yr = box(a, b)
        blo, bhi = C.bounds(poly, xr, yr)
        for frac in (Fr(0), Fr(random.randrange(1, 1000), 1000), Fr(1)):
            x, y = point(mpf(a + (b - a) * frac))
            val = ev(poly, x, y)
            good = (mpf(xr[0]) - tol <= x <= mpf(xr[1]) + tol and mpf(yr[0]) - tol <= y <= mpf(yr[1]) + tol
                    and mpf(blo) - tol <= val <= mpf(bhi) + tol)
            nbad += not good
    allok &= nbad == 0
    print(f"   {name}: {ncell} random cells, 3 points each, violations: {nbad}")
print("   cell logic consistent:", allok)
