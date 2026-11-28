"""Exact value of J(b) = integral over the torus of |d_z (q/p)|^2 for

    p = 3/2 - (cos x + cos y)/2 - cos x cos y / 2
    q = (1-b)(sin x + i sin y) + b (sin x cos y + i sin y cos x)

Every step is exact rational arithmetic in sympy, no numeric identification.

1. t = tan(x/2), s = tan(y/2): the integrand times dx dy is
   N(t,s,b) / [(1+s^2)(1+t^2)(s^2 t^2 + s^2 + t^2)^4] dt ds, N a polynomial.
2. Monomials odd in t or in s integrate to zero and are dropped.
3. With c = t/sqrt(1+t^2) in (0,1): s^2 t^2 + s^2 + t^2 = (s^2 + c^2)/(1-c^2).
   Inner integral over s = 2 pi i (residue at s = i  +  residue at s = i c).
4. Outer integral: dt = dc/(1-c^2)^(3/2), then c = 2u/(1+u^2), u in (0,1),
   which makes the integrand rational in u.
"""
import sympy as sp

t, s, b, c, u = sp.symbols("t s b c u")

cx, sx = (1 - t**2) / (1 + t**2), 2 * t / (1 + t**2)
cy, sy = (1 - s**2) / (1 + s**2), 2 * s / (1 + s**2)

p = sp.Rational(3, 2) - (cx + cy) / 2 - cx * cy / 2
dq = ((1 - b) * (cx + cy) + 2 * b * cx * cy) / 2           # d_z q (real)
dp_re, dp_im = sx * (1 + cy) / 4, -sy * (1 + cx) / 4        # d_z p
q_re, q_im = sx * ((1 - b) + b * cy), sy * ((1 - b) + b * cx)
n_re = p * dq - (q_re * dp_re - q_im * dp_im)
n_im = -(q_re * dp_im + q_im * dp_re)
F = sp.cancel((n_re**2 + n_im**2) / p**4 * 4 / ((1 + t**2) * (1 + s**2)))
num, den = sp.fraction(F)
lead = sp.Poly(den, t, s).LC()
num, den = sp.expand(num / lead), sp.expand(den / lead)
assert sp.expand(den - (s**2 + 1) * (t**2 + 1) * (s**2 * t**2 + s**2 + t**2) ** 4) == 0

P = sp.Poly(num, t, s)
even = sum(co * t**i * s**j for (i, j), co in P.terms() if i % 2 == 0 and j % 2 == 0)
T2 = c**2 / (1 - c**2)                                      # t^2
even = sp.expand(even).subs(t, sp.sqrt(T2))                 # only even powers of t remain
even = sp.cancel(even)
# denominator in terms of c: (s^2+1) (1+t^2) ((s^2+c^2)/(1-c^2))^4, 1+t^2 = 1/(1-c^2)
pref = (1 - c**2) ** 5
g = even * pref                                             # integrand = g / [(s^2+1)(s^2+c^2)^4]

res_i = sp.cancel((g / ((s + sp.I) * (s**2 + c**2) ** 4)).subs(s, sp.I))
G = g / ((s**2 + 1) * (s + sp.I * c) ** 4)
res_c = sp.cancel(sp.diff(G, s, 3).subs(s, sp.I * c) / 6)
inner = sp.cancel(sp.expand(2 * sp.pi * sp.I * (res_i + res_c)) / sp.pi)   # inner integral / pi
assert sp.im(sp.Poly(sp.numer(inner), c, b).LC()) == 0

# outer: integral over all t = 2 * integral_0^1 inner(c) (1-c^2)^(-3/2) dc
sub = {c: 2 * u / (1 + u**2)}
root = (1 - u**2) / (1 + u**2)                              # sqrt(1-c^2) for 0<u<1
integrand = sp.cancel(inner.subs(sub) / root**3 * 2 * (1 - u**2) / (1 + u**2) ** 2)
Jb = sp.Poly(sp.numer(integrand), b)
out = []
for k, co in enumerate(Jb.all_coeffs()[::-1]):
    val = 2 * sp.integrate(sp.cancel(co / sp.denom(integrand)), (u, 0, 1))
    val = sp.simplify(val)
    out.append(val)
    print(f"J{k}/pi =", val, flush=True)

J = sum(v * b**k for k, v in enumerate(out))
bs = sp.solve(sp.diff(J, b), b)[0]
print("b* =", bs, "  J(b*)/pi =", sp.simplify(J.subs(b, bs)), "  kappa = 2 J/pi =", sp.simplify(2 * J.subs(b, bs)))
