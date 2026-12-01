"""Probe: odd part of the y-integrated density in u = cos(x/2)/sqrt(cos^2(x/2) + 2A sin^2(x/2)).
Not part of any proof. Prints sizes of the rational integrands and their denominators."""
import sympy as sp, time
X, Y, A, b, w, u, tt, s2 = sp.symbols("X Y A b w u t s2")
t0 = time.time()
al, be = A + 1 - A*X, A + (1-A)*X
p = al - be*Y
dq = ((1-b)*(X+Y) + 2*b*X*Y)/2
reN = p*dq - ((1-X**2)*(1-b+b*Y)*(A+(1-A)*Y) + (1-Y**2)*(1-b+b*X)*be)/2
imN2 = (1-X**2)*(1-Y**2)*((Y-X)*(1-A-b)/2)**2
G = sp.expand(reN**2 + imN2)
Gw = sp.Poly(sp.expand(sp.together(G.subs(Y, (al - w)/be))*be**4), w)
c = {j: sp.cancel(Gw.coeff_monomial(w**j)/be**4) for j in range(5)}
S2 = (1-X)*(2*A+1-(2*A-1)*X)
odd = sp.cancel(c[3]/S2 + c[2]*al/S2**2 + c[1]*(2*al**2+be**2)/(2*S2**3) + c[0]*al*(2*al**2+3*be**2)/(2*S2**4))
# x in (0,pi): X = 1 - 2 s^2, s^2 = (1-u^2)/(1+t u^2), A = (1+t)/2.
# odd/S dx = -odd(s^2) (1+t s^2) / (s^2 (1+t)) du  * (S = 2 s R, R c = u(1+t s^2), ds = -u(1+ts^2)^2/(s(1+t)) du)
# dx = 2 ds / c ; integrand f dx with f = odd/S: odd/(2 s R) * 2/c * ds = odd/(s R c) ds
sub = {A: (1+tt)/2}
oddt = sp.cancel(odd.subs(sub).subs(X, 1 - 2*s2))
gu = sp.cancel((-4*oddt*(1+tt*s2)**2/(1+tt)).subs(s2, (1-u**2)/(1+tt*u**2)))  # odd = Rodd, inner/2pi = c4 + S*Rodd
num, den = sp.fraction(gu)
print("u-integrand: num terms", len(sp.Poly(num, u, tt, b).terms()), "degree u", sp.Poly(num, u).degree(), "den", sp.factor(den))
# even part: c4 in x; in X with beta^4
print("c4 numerator terms", len(sp.Poly(sp.numer(c[4]), X, A, b).terms()))
print(time.time()-t0)
# exceptional parameter values of the partial fractions in u
for k in range(3):
    fk = sp.cancel(sp.Poly(num, b).coeff_monomial(b**k) / den)
    pf = sp.apart(fk, u)
    dens = set()
    for term in sp.Add.make_args(pf):
        dens.add(sp.factor(sp.denom(sp.together(term))))
    print("k", k, "partial fraction denominators:", dens)
