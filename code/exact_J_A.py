"""Exact J(A, b) = integral over the torus of |d_z (q_b / p_A)|^2 for

    p_A = (A+1) - A (cos x + cos y) - (1-A) cos x cos y        (A > 1/2)
    q_b = (1-b)(sin x + i sin y) + b (sin x cos y + i sin y cos x)

Generalises exact_J.py (which is the case A = 1/2). Exact symbolic arithmetic, no
numeric identification. Result has the form

    J(A, b)/pi = sum_k b^k [ R_k(h^2) + S_k(h^2) * L(h) ],   h = sqrt(2A-1),  L = arctan(h)/h,

with R_k, S_k rational functions of h^2 with rational coefficients.

Method. X = cos x, Y = cos y, p = al - be Y with al = A+1-A X, be = A+(1-A) X.
|p d_z q - q d_z p|^2 = G(X, Y), a polynomial (terms odd in sin x or sin y drop out).
1. y integral: write G = sum_j c_j(X) w^j, w = al - be Y, and use
   (1/2pi) int dy w^-m = M_m, M_1 = 1/S, M_2 = al/S^3, M_3 = (2al^2+be^2)/(2S^5),
   M_4 = al(2al^2+3be^2)/(2S^7), S^2 = al^2-be^2 = (1-X)(2A+1-(2A-1)X).
2. x integral of the M_1..M_4 part: v^2 = (2A+1-(2A-1)X)/(1+X) makes it a rational
   function of v on (1, inf); partial fractions, then elementary integrals.
3. x integral of the c_4 part: t = tan(x/2), rational on the real line.

Usage: python exact_J_A.py           (writes out_exact_J_A.txt)
"""
import sys
import time

import sympy as sp

X, Y, A, b, w, v, t = sp.symbols("X Y A b w v t")
h = sp.symbols("h", positive=True)
LS = sp.Symbol("L")          # stands for arctan(h)/h


def build_G():
    al, be = A + 1 - A * X, A + (1 - A) * X
    p = al - be * Y
    dq = ((1 - b) * (X + Y) + 2 * b * X * Y) / 2                      # d_z q, real
    reN = p * dq - ((1 - X**2) * (1 - b + b * Y) * (A + (1 - A) * Y)
                    + (1 - Y**2) * (1 - b + b * X) * be) / 2
    # Im N = -(sin x sin y / 2) (Y - X)(1 - A - b)
    imN2 = (1 - X**2) * (1 - Y**2) * ((Y - X) * (1 - A - b) / 2) ** 2
    return sp.expand(reN**2 + imN2), al, be


def closed_form():
    """The result, written in A. L = arctan(sqrt(2A-1))/sqrt(2A-1). Asserted in main()."""
    d = (2 * A - 1) ** 2
    j0 = ((20 * A**4 - 24 * A**3 + 9 * A**2 - 2 * A + 2) / (12 * A) - 2 * A * (A - 1) ** 2 * LS) / d
    j1 = (2 * (4 * A**3 - 7 * A**2 + 3 * A - 1) / (3 * A) - 4 * A * (A - 1) * LS) / d
    j2 = (2 * (3 * A**2 - 2 * A + 1) / (3 * A) + 4 * A * (A - 1) * LS) / d
    return j0, j1, j2


def main():
    t0 = time.time()
    G, al, be = build_G()
    # expand in w: Y = (al - w)/be
    Gw = sp.Poly(sp.expand(sp.together(G.subs(Y, (al - w) / be)) * be**4), w)
    c = {j: sp.together(Gw.coeff_monomial(w**j) / be**4) for j in range(5)}
    S2 = (1 - X) * (2 * A + 1 - (2 * A - 1) * X)
    assert sp.expand(al**2 - be**2 - S2) == 0
    Rodd = (c[3] / S2 + c[2] * al / S2**2 + c[1] * (2 * al**2 + be**2) / (2 * S2**3)
            + c[0] * al * (2 * al**2 + 3 * be**2) / (2 * S2**4))
    # v substitution, A = (1+h^2)/2
    Asub = (1 + h**2) / 2
    Xv = (2 * Asub + 1 - v**2) / (v**2 + h**2)
    integrand_v = sp.cancel(sp.together((16 * A * Rodd).subs(A, Asub).subs(X, Xv) * v**2 / (v**2 + h**2) ** 2))
    Xt = (1 - t**2) / (1 + t**2)
    integrand_t = sp.cancel(sp.together(c[4].subs(A, Asub).subs(X, Xt) * 2 / (1 + t**2)))
    print("setup done", round(time.time() - t0, 1), "s", flush=True)

    out = {}
    for k in range(3):
        fv = sp.cancel(sp.Poly(sp.numer(integrand_v), b).coeff_monomial(b**k) / sp.denom(integrand_v))
        ft = sp.cancel(sp.Poly(sp.numer(integrand_t), b).coeff_monomial(b**k) / sp.denom(integrand_t))
        print(f"k={k}: denominators v:", sp.factor(sp.denom(fv)), " t:", sp.factor(sp.denom(ft)), flush=True)
        pv = sp.apart(fv, v)
        Iv = 0
        for term in sp.Add.make_args(pv):
            Iv += sp.integrate(term, (v, 1, sp.oo))
        pt = sp.apart(ft, t)
        It = 0
        for term in sp.Add.make_args(pt):
            It += sp.integrate(term, (t, -sp.oo, sp.oo))
        tot = sp.simplify(2 * (Iv + It))        # J = 2 pi (Iv + It)
        # normalise the transcendentals: atan(1/h) = pi/2 - atan(h)
        tot = tot.rewrite(sp.atan)
        tot = tot.subs(sp.atan(1 / h), sp.pi / 2 - sp.atan(h))
        tot = sp.expand(tot.subs(sp.atan(h), LS * h))
        assert not tot.has(sp.pi) and not tot.has(sp.atan), "unexpected transcendental left over"
        tot = sp.collect(sp.expand(tot), [LS], evaluate=False)
        assert set(tot.keys()) <= {LS, sp.Integer(1)}
        out[k] = {key: sp.factor(sp.cancel(val)) for key, val in tot.items()}
        print(f"J{k}/pi =", out[k], round(time.time() - t0, 1), "s", flush=True)
        expr = out[k].get(sp.Integer(1), 0) + out[k].get(LS, 0) * LS
        diff = sp.cancel(sp.together(expr - closed_form()[k].subs(A, Asub)))
        assert diff == 0, "closed form in A does not match"
        # A = 1/2 limit (h -> 0) must reproduce exact_J.py: 23/40, -22/15, 32/15
        lim = sp.limit(expr.subs(LS, sp.atan(h) / h), h, 0)
        print(f"   limit A -> 1/2: {lim}   (exact_J.py: {[sp.Rational(23, 40), sp.Rational(-22, 15), sp.Rational(32, 15)][k]})", flush=True)
        assert lim == [sp.Rational(23, 40), sp.Rational(-22, 15), sp.Rational(32, 15)][k]
    print("closed form in A verified:", flush=True)
    for k, e in enumerate(closed_form()):
        print(f"   J{k}/pi = {e}", flush=True)
    return out


if __name__ == "__main__":
    res = main()
    with open("out_exact_J_A.txt", "w") as f:
        f.write("J(A,b)/pi = J0 + J1 b + J2 b^2, h = sqrt(2A-1), L = arctan(h)/h\n")
        for k, d in res.items():
            f.write(f"J{k}/pi in h: {d}\n")
        for k, e in enumerate(closed_form()):
            f.write(f"J{k}/pi in A: {e}\n")
        f.write("asserted: closed form in A equals the integral; limits at A = 1/2 are 23/40, -22/15, 32/15\n")
