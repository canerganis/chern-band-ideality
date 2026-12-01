"""Generate the polynomial data for the Lean proof of Lemma appK:closed (Qgeo/TorusData.lean).

Nothing here is trusted: every identity is re-proved in Lean by `ring`/`field_simp`. The script
only finds the polynomials and checks, symbolically, that the pieces assemble to the closed form.

Pipeline (real A in (1/2, 1), t = 2A - 1, h = sqrt t):
  G(X,Y) beta^4 = sum_j P_j(X) w^j,  w = al - be Y,  al = A+1-A X,  be = A+(1-A) X
  int_{-pi}^{pi} G/w^4 dy = 2 pi [ P4/be^4 + S * Rodd ],  S^2 = S2 = al^2 - be^2
  Rodd = (P3 + P2 Mp2 + P1 Mp3 + P0 Mp4)/(be^4 S2) = NR(X)/(8 be^4 Q^4),  Q = 2A+1-(2A-1)X
  x in (0, pi): u = cos(x/2)/sqrt(cos^2(x/2) + 2A sin^2(x/2)),  X = Xof(u) = 1 - 2(1-u^2)/(1+t u^2)
  S Rodd dx = gU(u) du,  gU = -8A Rodd(Xof u)/(1+t u^2)^2 = NU(u)/(DU (t+u^2)^4 (1+t u^2))
  gU = poly(u^2) + sum_k bk/(t+u^2)^k + c/(1+t u^2)
  P4 = sum_j e_j be^j
"""
import sympy as sp
import time
import sys

X, Y, A, b, w, u, t, L, PI = sp.symbols("X Y A b w u t L PI")
h = sp.symbols("h", positive=True)
T0 = time.time()


def log(*a):
    print(*a, round(time.time() - T0, 1), "s", flush=True)


al, be = A + 1 - A * X, A + (1 - A) * X
p = al - be * Y
dq = ((1 - b) * (X + Y) + 2 * b * X * Y) / 2
reN = p * dq - ((1 - X**2) * (1 - b + b * Y) * (A + (1 - A) * Y) + (1 - Y**2) * (1 - b + b * X) * be) / 2
imN2 = (1 - X**2) * (1 - Y**2) * ((Y - X) * (1 - A - b) / 2) ** 2
G = sp.expand(reN**2 + imN2)

Gw = sp.Poly(sp.expand(sp.together(G.subs(Y, (al - w) / be)) * be**4), w)
P = [sp.expand(Gw.coeff_monomial(w**j)) for j in range(5)]
assert sp.expand(G * be**4 - sum(P[j] * (al - be * Y) ** j for j in range(5))) == 0
log("P_j done; terms", [len(sp.Add.make_args(q)) for q in P])

S2 = sp.expand(al**2 - be**2)
Q = 2 * A + 1 - (2 * A - 1) * X
assert sp.expand(S2 - (1 - X) * Q) == 0
Mp = {1: 1, 2: al / S2, 3: (2 * al**2 + be**2) / (2 * S2**2), 4: al * (2 * al**2 + 3 * be**2) / (2 * S2**3)}
Rodd = (P[3] + P[2] * Mp[2] + P[1] * Mp[3] + P[0] * Mp[4]) / (be**4 * S2)
NR = sp.cancel(sp.together(Rodd * 8 * be**4 * Q**4))
assert sp.denom(NR) == 1, sp.denom(NR)
NR = sp.expand(NR)
log("NR polynomial; terms", len(sp.Add.make_args(NR)), "degX", sp.Poly(NR, X).degree())

# u substitution
Asub = (1 + t) / 2
Xof = 1 - 2 * (1 - u**2) / (1 + t * u**2)
assert sp.simplify(be.subs(A, Asub).subs(X, Xof) - (t + u**2) / (1 + t * u**2)) == 0
assert sp.simplify(Q.subs(A, Asub).subs(X, Xof) - 2 * (1 + t) / (1 + t * u**2)) == 0
dNR = sp.Poly(NR, X).degree()
NU = sp.expand(sp.cancel(NR.subs(A, Asub).subs(X, Xof) * (1 + t * u**2) ** dNR))
assert sp.denom(sp.together(NU)) == 1
log("NU; terms", len(sp.Add.make_args(NU)), "deg u", sp.Poly(NU, u).degree())
# gU = -8A Rodd(Xof)/(1+tu^2)^2 = -8A NR/(8 be^4 Q^4 (1+tu^2)^2)
#    = -A NU (1+tu^2)^(8-dNR-2) / ( (t+u^2)^4 16 (1+t)^4 )
gU = sp.cancel(-Asub * NU * (1 + t * u**2) ** (8 - dNR - 2) / ((t + u**2) ** 4 * 16 * (1 + t) ** 4))
log("gU denominator", sp.factor(sp.denom(gU)))

pf = sp.apart(gU, u)
poly_part, bk, cc = 0, {k: 0 for k in range(1, 5)}, 0
for term in sp.Add.make_args(pf):
    n, d = sp.fraction(sp.together(term))
    df = sp.factor(d)
    if not df.has(u):
        poly_part += term
        continue
    matched = False
    for k in range(1, 5):
        r = sp.cancel(term * (t + u**2) ** k)
        if not sp.denom(r).has(u) and not r.has(u):
            bk[k] += r
            matched = True
            break
    if matched:
        continue
    r = sp.cancel(term * (1 + t * u**2))
    assert not r.has(u), term
    cc += r
poly_part = sp.expand(poly_part)
bk = {k: sp.factor(v) for k, v in bk.items()}
cc = sp.factor(cc)
assert sp.cancel(gU - (poly_part + sum(bk[k] / (t + u**2) ** k for k in bk) + cc / (1 + t * u**2))) == 0
log("partial fractions; poly degree", sp.Poly(poly_part, u).degree())

# antiderivative of sum bk/(t+u^2)^k:  u (r1/(t+u^2) + r2/(t+u^2)^2 + r3/(t+u^2)^3) + kap/(t+u^2) integrated
r1, r2, r3, kap = sp.symbols("r1 r2 r3 kap")
Rr = u * (r1 / (t + u**2) + r2 / (t + u**2) ** 2 + r3 / (t + u**2) ** 3)
eq = sp.together(sp.diff(Rr, u) + kap / (t + u**2) - sum(bk[k] / (t + u**2) ** k for k in bk))
sol = sp.solve(sp.Poly(sp.numer(eq), u).all_coeffs(), [r1, r2, r3, kap], dict=True)[0]
sol = {k: sp.factor(v) for k, v in sol.items()}
log("reduction solved")
poly_int = sp.integrate(poly_part, u)

# value of int_0^1 gU:  poly_int(1) + R(1) - R(0) + kap * atan(1/h)/h + cc * atan(h)/h
R1 = sp.cancel(Rr.subs(sol).subs(u, 1))
val_rat = sp.cancel(poly_int.subs(u, 1) + R1)
# atan(1/h) = PI/2 - atan h, atan h = h L, h^2 = t
Iu = val_rat + sol[kap] * (PI / 2 - h * L) / h + cc * L          # cc * atan(h)/h = cc * L

# c4 part: P4 = sum_j e_j be^j
Bs = sp.symbols("Bs")
P4B = sp.expand(P[4].subs(X, (Bs - A) / (1 - A)))
e = [sp.factor(sp.Poly(P4B, Bs).coeff_monomial(Bs**j)) for j in range(5)]
assert sp.Poly(P4B, Bs).degree() <= 4
al2, be2 = A, A - 1          # be(X) = al2 - be2 * cos x
S2b = al2**2 - be2**2       # = 2A - 1 = h^2
Mpb = {1: 1, 2: al2 / S2b, 3: (2 * al2**2 + be2**2) / (2 * S2b**2), 4: al2 * (2 * al2**2 + 3 * be2**2) / (2 * S2b**3)}
Ec = e[4] + sum(e[4 - m] * Mpb[m] for m in range(1, 5)) / h          # int_0^pi P4/be^4 = PI * Ec
log("c4 part")

Jpi = 4 * (PI * Ec - Iu)
Jpi = sp.expand(sp.cancel(sp.together(Jpi.subs(A, Asub).subs(t, h**2))))
d = (2 * A - 1) ** 2
j0 = ((20 * A**4 - 24 * A**3 + 9 * A**2 - 2 * A + 2) / (12 * A) - 2 * A * (A - 1) ** 2 * L) / d
j1 = (2 * (4 * A**3 - 7 * A**2 + 3 * A - 1) / (3 * A) - 4 * A * (A - 1) * L) / d
j2 = (2 * (3 * A**2 - 2 * A + 1) / (3 * A) + 4 * A * (A - 1) * L) / d
target = (j0 + j1 * b + j2 * b**2).subs(A, (1 + h**2) / 2)
diff = sp.cancel(sp.together(Jpi - target))
log("FINAL CHECK J/pi - closed form =", diff)
assert diff == 0

data = dict(P=P, NR=NR, dNR=dNR, NU=NU, gU=gU, poly_part=poly_part, bk=bk, cc=cc, sol=sol,
            poly_int=poly_int, e=e)
import pickle
pickle.dump(data, open("sim/torus_data.pkl", "wb"))
log("saved")
