"""Certificate for the one variable inequality behind proof_kappa1.md (Proposition 5).

Claim.  For A > 0 let  Phi(A) = j0 - j1^2/(4 j2)  with j0, j1, j2 the closed forms of
disp_theory.md Proposition 6 (exact_J_A.py), where  L = L(t) = int_0^1 ds/(1 + t s^2),  t = 2A - 1
(L = arctan(h)/h for t = h^2 > 0,  L = artanh(g)/g for t = -g^2 < 0).  Then

    (I)   Phi(A)   > 31/96    for 0 < A < 1/2,
    (II)  A Phi(A) > 31/192   for A > 1/2,

so  kappa(A) = max(2, 4A) Phi(A) >= 31/48  with equality only at A = 1/2.

Since j2 > 0, (I) and (II) are equivalent to  Delta_c = 4 j2 (j0 - c) - j1^2 > 0  with c = 31/96 and
c = 31/(192 A).  The script has two parts.

Part A (sympy, exact polynomial identities, no floating point).
  r_k, s_k polynomials with  A t^2 j_k = r_k + A^2 s_k L.
  With M = L_3(t) = int_0^1 s^6/(1 + t s^2) ds one has  L = 1 - t/3 + t^2/5 - t^3 M,  and
     A j_k = rho_k(t) - A^2 s_k t M                         (rho_k polynomials, division exact),
     A^2 Delta_I  = t E_I(t, M),   A^2 Delta_II = t E_II(t, M)   (division exact).
  Tail forms:
     A^2 t^4 Delta_II = A^7 W(eps, L),  eps = 1/A,  W = L U(eps, L) + eps V(eps),
     A^2 t^4 Delta_I  = A Y1(A, Lam),   Lam = A L.

Part B (exact rational arithmetic, class fractions.Fraction, no floating point in any decision).
  B1  E_I  < 0 on t in [-gmax^2, 0]        (cells in g, t = -g^2, bisection)
  B2  E_II > 0 on t in [0, hc^2]           (cells in h, t = h^2, bisection)
  B2' W    > 0 on h in [hc, hmax]          (cells in h, bisection)
  B3  Y1   > 0 on (A, Lam) in [0, A0] x [0, Lam0],  A0 = (1 - gmax^2)/2,  Lam0 >= sup A L
  B4  U > 0 and V > 0 on (eps, L) in [0, eps1] x [0, L(hmax)],  eps1 = 2/(1 + hmax^2)

  Enclosures.  arctan and log of rational arguments are enclosed between rational numbers by their
  Taylor series with explicit remainders (alternating series for arctan, geometric tail for artanh),
  after argument reduction (Machin's formula for pi).  M = L_3 is decreasing in t, so on a cell its
  range is enclosed by the enclosures at the two endpoints.
  Polynomial bounds.  All variables are >= 0 on every cell, so for a monomial c x^i y^j the lower
  bound is c xlo^i ylo^j if c > 0 and c xhi^i yhi^j if c < 0 (and the reverse for the upper bound).

Usage: python cert_kappa1.py      (writes out_cert_kappa1.txt, about a minute)
"""
import sys
import time
from fractions import Fraction as Fr
from math import floor, ceil

import sympy as sp

PBITS = 160          # enclosures are rounded outward to multiples of 2^-PBITS
OUT = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)


# ----------------------------------------------------------------------------------------------
# Part A: exact identities
# ----------------------------------------------------------------------------------------------
def part_A():
    A, L, t, M, eps, Lam = sp.symbols("A L t M eps Lam")
    R = sp.Rational
    r = [(20 * A**4 - 24 * A**3 + 9 * A**2 - 2 * A + 2) / 12,
         2 * (4 * A**3 - 7 * A**2 + 3 * A - 1) / 3,
         2 * (3 * A**2 - 2 * A + 1) / 3]
    s = [-2 * (A - 1) ** 2, -4 * (A - 1), 4 * (A - 1)]
    # A1: these are the closed forms of disp_theory.md Proposition 6, taken from exact_J_A.closed_form()
    # (the function that exact_J_A.py asserts to be equal to the integral); importing runs nothing.
    import exact_J_A
    d = (2 * A - 1) ** 2
    cf = [e.subs({exact_J_A.A: A, exact_J_A.LS: L}) for e in exact_J_A.closed_form()]
    for k in range(3):
        assert sp.cancel(cf[k] - (r[k] + A**2 * s[k] * L) / (A * d)) == 0
    # A2: rho_k
    At = (1 + t) / 2
    P3 = 1 - t / 3 + t**2 / 5
    rho, sg = [], []
    for k in range(3):
        e = sp.Poly(sp.expand((r[k] + A**2 * s[k] * P3).subs(A, At)), t)
        qq, rem = sp.div(e, sp.Poly(t**2, t))
        assert rem.is_zero
        rho.append(qq.as_expr())
        sg.append(sp.expand((A**2 * s[k]).subs(A, At)))
    aj = [rho[k] - sg[k] * t * M for k in range(3)]            # = A j_k when M = L_3(t)

    def E_for(cA):                                             # cA = c * A
        e = sp.Poly(sp.expand(4 * aj[2] * (aj[0] - cA) - aj[1] ** 2), t, M)
        qq, rem = sp.div(e, sp.Poly(t, t, M))
        assert rem.is_zero
        return sp.Poly(qq.as_expr(), t, M)

    EI = E_for(R(31, 96) * At)
    EII = E_for(R(31, 192))
    assert EI.as_expr().subs({t: 0, M: R(1, 7)}) == R(-97, 1575)
    assert EII.as_expr().subs({t: 0, M: R(1, 7)}) == R(988, 1575)
    # A4: tail forms
    NII = sp.expand(4 * (r[2] + A**2 * s[2] * L) * (r[0] + A**2 * s[0] * L - R(31, 192) * (2 * A - 1) ** 2)
                    - (r[1] + A**2 * s[1] * L) ** 2)
    W = sp.expand(NII.subs(A, 1 / eps) * eps**7)
    assert W.is_polynomial(eps, L)
    V = sp.cancel(W.subs(L, 0) / eps)
    U = sp.cancel((W - W.subs(L, 0)) / L)
    assert sp.expand(W - L * U - eps * V) == 0
    NI = sp.expand(4 * (r[2] + A * s[2] * Lam) * (r[0] + A * s[0] * Lam - R(31, 96) * A * (2 * A - 1) ** 2)
                   - (r[1] + A * s[1] * Lam) ** 2)
    Y1 = sp.cancel(NI / A)
    assert sp.expand(NI - A * Y1) == 0
    polys = dict(EI=sp.Poly(EI.as_expr(), t, M), EII=sp.Poly(EII.as_expr(), t, M),
                 W=sp.Poly(W, eps, L), U=sp.Poly(sp.expand(U), eps, L),
                 V=sp.Poly(sp.expand(V), eps, L), Y1=sp.Poly(sp.expand(Y1), A, Lam))
    say("Part A: all polynomial identities hold exactly.")
    say("  rho_0 =", sp.factor(rho[0]))
    say("  rho_1 =", sp.factor(rho[1]))
    say("  rho_2 =", sp.factor(rho[2]))
    for name in ("EI", "EII", "W", "U", "V", "Y1"):
        say(f"  {name} =", polys[name].as_expr())
    say("  E_I(0, 1/7) = -97/1575,  E_II(0, 1/7) = 988/1575")
    out = {}
    for name, pl in polys.items():
        out[name] = {mon: Fr(int(co.p), int(co.q)) for mon, co in pl.terms()}
    return out


# ----------------------------------------------------------------------------------------------
# Part B: rational enclosures
# ----------------------------------------------------------------------------------------------
def rdown(x):
    return Fr(floor(x * (1 << PBITS)), 1 << PBITS)


def rup(x):
    return Fr(ceil(x * (1 << PBITS)), 1 << PBITS)


def atan_small(x):
    """Enclosure of arctan(x), x rational, |x| <= 1/2. Alternating series, decreasing terms."""
    assert abs(x) <= Fr(1, 2)
    if x == 0:
        return Fr(0), Fr(0)
    if x < 0:
        lo, hi = atan_small(-x)
        return -hi, -lo
    tol = Fr(1, 1 << (PBITS + 8))
    S, n, pw, x2 = Fr(0), 0, x, x * x
    while True:
        term = pw / (2 * n + 1)
        if n % 2 == 0 and term < tol:          # S has an even number of terms: S <= arctan x <= S + term
            return rdown(S), rup(S + term)
        S += term if n % 2 == 0 else -term
        n += 1
        pw *= x2


def artanh_small(u):
    """Enclosure of artanh(u), u rational, 0 <= u <= 1/3. Positive series, geometric tail."""
    assert 0 <= u <= Fr(1, 3)
    if u == 0:
        return Fr(0), Fr(0)
    tol = Fr(1, 1 << (PBITS + 8))
    S, n, pw, u2 = Fr(0), 0, u, u * u
    while True:
        tail = pw / ((2 * n + 1) * (1 - u2))   # sum_{m>=n} u^(2m+1)/(2m+1) <= u^(2n+1)/((2n+1)(1-u^2))
        if tail < tol:
            return rdown(S), rup(S + tail)
        S += pw / (2 * n + 1)
        n += 1
        pw *= u2


_a5, _a239 = atan_small(Fr(1, 5)), atan_small(Fr(1, 239))
PI_LO, PI_HI = 16 * _a5[0] - 4 * _a239[1], 16 * _a5[1] - 4 * _a239[0]     # Machin
LN2_LO, LN2_HI = 2 * artanh_small(Fr(1, 3))[0], 2 * artanh_small(Fr(1, 3))[1]


def atan_enc(h):
    """Enclosure of arctan(h), h rational > 0."""
    assert h > 0
    if h <= Fr(1, 2):
        return atan_small(h)
    if h < 2:                                  # arctan h = pi/4 + arctan((h-1)/(h+1)), |arg| <= 1/3
        lo, hi = atan_small((h - 1) / (h + 1))
        return PI_LO / 4 + lo, PI_HI / 4 + hi
    lo, hi = atan_small(1 / h)                 # arctan h = pi/2 - arctan(1/h)
    return PI_LO / 2 - hi, PI_HI / 2 - lo


def ln_enc(x):
    """Enclosure of ln(x), x rational >= 1."""
    assert x >= 1
    n = 0
    while x >= 2:
        x /= 2
        n += 1
    lo, hi = artanh_small((x - 1) / (x + 1))   # ln y = 2 artanh((y-1)/(y+1)), y in [1,2)
    return n * LN2_LO + 2 * lo, n * LN2_HI + 2 * hi


_cache = {}


def L_pos(h):
    """Enclosure of L(t) at t = h^2, h rational >= 0."""
    if h == 0:
        return Fr(1), Fr(1)
    key = ("p", h)
    if key not in _cache:
        lo, hi = atan_enc(h)
        _cache[key] = (rdown(lo / h), rup(hi / h))
    return _cache[key]


def L_neg(g):
    """Enclosure of L(t) at t = -g^2, 0 <= g < 1 rational: artanh(g)/g = ln((1+g)/(1-g))/(2g)."""
    if g == 0:
        return Fr(1), Fr(1)
    key = ("n", g)
    if key not in _cache:
        lo, hi = ln_enc((1 + g) / (1 - g))
        _cache[key] = (rdown(lo / (2 * g)), rup(hi / (2 * g)))
    return _cache[key]


def M_pos(h):
    """Enclosure of L_3(t) = (1 - t/3 + t^2/5 - L)/t^3 at t = h^2."""
    if h == 0:
        return Fr(1, 7), Fr(1, 7)
    t = h * h
    lo, hi = L_pos(h)
    base = 1 - t / 3 + t * t / 5
    # L_3 is positive and decreasing with L_3(0) = 1/7, so 0 < L_3(t) <= 1/7 for t >= 0
    return max(rdown((base - hi) / t**3), Fr(0)), min(rup((base - lo) / t**3), Fr(1, 7))


def M_neg(g):
    """Enclosure of L_3(t) at t = -g^2: (L - 1 - tau/3 - tau^2/5)/tau^3, tau = g^2."""
    if g == 0:
        return Fr(1, 7), Fr(1, 7)
    tau = g * g
    lo, hi = L_neg(g)
    base = 1 + tau / 3 + tau * tau / 5
    # L_3 is decreasing with L_3(0) = 1/7, so L_3(t) >= 1/7 for t <= 0
    return max(rdown((lo - base) / tau**3), Fr(1, 7)), rup((hi - base) / tau**3)


def bounds(poly, x, y):
    """Lower and upper bound of sum c x^i y^j on [x0,x1] x [y0,y1], 0 <= x0 <= x1, 0 <= y0 <= y1."""
    (x0, x1), (y0, y1) = x, y
    assert 0 <= x0 <= x1 and 0 <= y0 <= y1
    lo = hi = Fr(0)
    for (i, j), c in poly.items():
        a, b = c * x0**i * y0**j, c * x1**i * y1**j
        if c > 0:
            lo += a
            hi += b
        else:
            lo += b
            hi += a
    return lo, hi


def box_B1(ga, gb):
    """Cell g in [ga, gb], t = -g^2: ranges of (tau, M) = (g^2, L_3(-g^2)). M is increasing in tau."""
    return (ga * ga, gb * gb), (M_neg(ga)[0], M_neg(gb)[1])


def box_B2(ha, hb):
    """Cell h in [ha, hb], t = h^2: ranges of (t, M) = (h^2, L_3(h^2)). M is decreasing in t."""
    return (ha * ha, hb * hb), (M_pos(hb)[0], M_pos(ha)[1])


def box_B2p(ha, hb):
    """Cell h in [ha, hb]: ranges of (eps, L) = (2/(1+h^2), L(h^2)). Both are decreasing in h."""
    return (2 / (1 + hb * hb), 2 / (1 + ha * ha)), (L_pos(hb)[0], L_pos(ha)[1])


def flip_t(poly):
    """Coefficients of poly(-tau, M) from those of poly(t, M)."""
    return {(i, j): (c if i % 2 == 0 else -c) for (i, j), c in poly.items()}


def bisect(name, a, b, test, maxdepth=40):
    """Certify test(lo, hi) > 0 on every cell of an adaptive partition of [a, b]. Returns stats."""
    stack, ncell, worst, minw = [(a, b, 0)], 0, None, b - a
    while stack:
        lo, hi, dep = stack.pop()
        val = test(lo, hi)
        if val > 0:
            ncell += 1
            worst = val if worst is None else min(worst, val)
            minw = min(minw, hi - lo)
        else:
            if dep >= maxdepth:
                say(f"  {name}: FAILED on [{lo}, {hi}]")
                return None
            mid = (lo + hi) / 2
            stack.append((mid, hi, dep + 1))
            stack.append((lo, mid, dep + 1))
    say(f"  {name}: certified on [{a}, {b}] with {ncell} cells, smallest cell width {float(minw):.3e}, "
        f"smallest certified margin {float(worst):.3e}")
    return ncell


def main():
    t0 = time.time()
    P = part_A()
    say(f"  ({time.time() - t0:.1f} s)")
    say(f"Part B: enclosures rounded outward to 2^-{PBITS}.")
    say(f"  pi in [{float(PI_LO):.17g}, {float(PI_HI):.17g}], width {float(PI_HI - PI_LO):.2e}")
    say(f"  ln 2 in [{float(LN2_LO):.17g}, {float(LN2_HI):.17g}], width {float(LN2_HI - LN2_LO):.2e}")

    gmax, hc, hmax = Fr(99, 100), Fr(1), Fr(8)
    ok = True

    # B1: E_I(t, M) < 0 for t = -tau, tau in [0, gmax^2]. Substitute t = -tau: sign (-1)^i.
    EIm = flip_t(P["EI"])

    def test_B1(ga, gb):
        return -bounds(EIm, *box_B1(ga, gb))[1]

    ok &= bisect("B1  E_I < 0, t = -g^2, g", Fr(0), gmax, test_B1) is not None

    # B2: E_II(t, M) > 0 for t = h^2, h in [0, hc]. M decreasing in t.
    def test_B2(ha, hb):
        return bounds(P["EII"], *box_B2(ha, hb))[0]

    ok &= bisect("B2  E_II > 0, t = h^2, h", Fr(0), hc, test_B2) is not None

    # B2': W(eps, L) > 0 for h in [hc, hmax], eps = 2/(1+h^2) and L both decreasing in h.
    def test_B2p(ha, hb):
        return bounds(P["W"], *box_B2p(ha, hb))[0]

    ok &= bisect("B2' W > 0, A = (1+h^2)/2, h", hc, hmax, test_B2p) is not None

    # B3: Y1 > 0 on [0, A0] x [0, Lam0].
    A0 = (1 - gmax * gmax) / 2
    x0 = 1 - gmax
    Lam0 = rup(x0 * ln_enc(2 / x0)[1] / (2 * gmax))    # A L <= x ln(2/x)/(2 g0), x = 1-g <= x0 < 2/e
    assert x0 < Fr(2, 3)                               # 2/e > 2/3, so x ln(2/x) is increasing on (0, x0]
    y1 = bounds(P["Y1"], (Fr(0), A0), (Fr(0), Lam0))[0]
    say(f"  B3  Y1 >= {float(y1):.6f} on [0, {A0}] x [0, {float(Lam0):.6f}]  (A0 = {float(A0):.6f})")
    ok &= y1 > 0

    # B4: U > 0, V > 0 on [0, eps1] x [0, L1].
    eps1, L1 = 2 / (1 + hmax * hmax), L_pos(hmax)[1]
    u = bounds(P["U"], (Fr(0), eps1), (Fr(0), L1))[0]
    v = bounds(P["V"], (Fr(0), eps1), (Fr(0), L1))[0]
    say(f"  B4  U >= {float(u):.6f}, V >= {float(v):.6f} on [0, {eps1}] x [0, {float(L1):.6f}]  "
        f"(A >= {float((1 + hmax * hmax) / 2)})")
    ok &= (u > 0) and (v > 0)

    say("RESULT:", "ALL CERTIFIED. kappa(A) > 31/48 for every A > 0, A != 1/2." if ok else "NOT CERTIFIED.")
    say(f"total time {time.time() - t0:.1f} s")
    with open("out_cert_kappa1.txt", "w") as f:
        f.write("\n".join(OUT) + "\n")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
