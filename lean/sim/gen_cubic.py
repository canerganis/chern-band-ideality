"""Coefficients and linear_combination cofactors for Qgeo/CubicAlg.lean (Lemma appK:cubic).

Not part of the proof: Lean checks the identity NumV = N3V + RemV itself. This script only finds
the cubic part N3, the remainder Rem (every term divisible by X^2, XY, Y^2, XUV or YUV) and the
cofactors of sin^2+cos^2-1 (x and y) and I^2+1. Run: python -I sim/gen_cubic.py
"""
import re
import sympy as sp

ii = sp.Symbol('ii')  # the imaginary unit as a plain symbol, as Lean's ring sees it
d = sp.symbols('d0:9')
A, s1, s2 = sp.symbols('A s1 s2')
sx, cx, sy, cy = sp.symbols('sx cx sy cy')
u, v, X, Y = sp.symbols('u v X Y')


def T9(c):
    return (c[0] + c[1]*cx + c[2]*cy + c[3]*(cx*cy) + c[4]*sx + c[5]*sy + c[6]*(sx*cy)
            + c[7]*(cx*sy) + c[8]*(sx*sy))


dX = [0, d[4], 0, d[6], -d[1], 0, -d[3], d[8], -d[7]]
dY = [0, 0, d[5], d[7], 0, -d[2], d[8], -d[3], -d[6]]
p = (A+1) - A*(cx+cy) - (1-A)*cx*cy + s1*sx*(1-cy) + s2*sy*(1-cx)
px = A*sx + (1-A)*sx*cy + s1*cx*(1-cy) + s2*sy*sx
py = A*sy + (1-A)*cx*sy + s1*sx*sy + s2*cy*(1-cx)
Num = (T9(dX) - ii*T9(dY))*p - T9(d)*(px - ii*py)
# q in Q: d0 = -(d1+d2+d3), d4 = 1 - d6, d5 = i - d7
Num = sp.expand(Num.subs({d[0]: -(d[1]+d[2]+d[3]), d[4]: 1-d[6], d[5]: ii-d[7]}))

# canonical form in u = sin x, X = 1 - cos x: u^2 -> 2X - X^2, ii^2 -> -1
Nc = sp.expand(Num.subs({sx: u, sy: v, cx: 1-X, cy: 1-Y}))
G0 = [u**2 - 2*X + X**2, v**2 - 2*Y + Y**2, ii**2 + 1]
_, Nc = sp.reduced(Nc, G0, u, v, ii, X, Y, order='lex')
P = sp.Poly(Nc, u, v, X, Y)
for (a, b, c, e), coef in P.terms():
    assert a + b + 2*c + 2*e >= 3, "terms of weight < 3 must cancel"
b1, b2 = P.coeff_monomial(u*X), P.coeff_monomial(u*Y)
b3, b4 = P.coeff_monomial(v*X), P.coeff_monomial(v*Y)
a = [b1/2, b3/2, b2/2, b4/2]  # coefficients of u^3, u^2 v, u v^2, v^3
N3 = a[0]*u**3 + a[1]*u**2*v + a[2]*u*v**2 + a[3]*v**3
Rem = sp.expand(Nc - (b1*u*X + b2*u*Y + b3*v*X + b4*v*Y)
                + b1*u*X**2/2 + b2*u*Y**2/2 + b3*v*X**2/2 + b4*v*Y**2/2)
gens = [X**2, X*Y, Y**2, X*u*v, Y*u*v]
R = {g: 0 for g in gens}
for mon, coef in sp.Poly(Rem, u, v, X, Y).terms():
    m = u**mon[0]*v**mon[1]*X**mon[2]*Y**mon[3]
    for g in gens:
        q, r = sp.div(m, g, u, v, X, Y)
        if r == 0:
            R[g] += coef*q
            break
    else:
        raise ValueError(mon)

# cofactors for Lean's linear_combination, in sx, cx, sy, cy, ii
Rem_sc = sum(g*R[g] for g in gens).subs({u: sx, v: sy, X: 1-cx, Y: 1-cy})
N3_sc = N3.subs({u: sx, v: sy})
f = sp.expand(Num - N3_sc - Rem_sc)
G = [sx**2 + cx**2 - 1, sy**2 + cy**2 - 1, ii**2 + 1]
Q, r = sp.reduced(f, G, sx, sy, ii, cx, cy, order='lex')
assert r == 0
assert sp.expand(sum(qq*g for qq, g in zip(Q, G)) - f) == 0


def lean(e):
    s = sp.sstr(sp.expand(e)).replace('**', '^')
    s = re.sub(r'\bd(\d)\b', r'd \1', s)
    return re.sub(r'\bii\b', 'I', s)


for i, x in enumerate(a):
    print(f"ca{i} := {lean(x)}")
for g, name in zip(gens, ['r1 (X^2)', 'r2 (XY)', 'r3 (Y^2)', 'r4 (XUV)', 'r5 (YUV)']):
    print(f"{name} := {lean(R[g])}")
for i, qq in enumerate(Q):
    print(f"cofactor {i+1} := {lean(qq)}")
print("a0 + i a3 =", sp.expand((a[0] + ii*a[3]).subs(ii, sp.I)))
