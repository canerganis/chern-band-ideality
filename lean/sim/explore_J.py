"""Size/structure probe for a Lean proof of Lemma appK:closed (not part of any proof).
Inner y-integral of G/p^4 as P0(X) + sum_m c_{4-m} M_m; check whether the beta^4 poles cancel."""
import sympy as sp, time
X, Y, A, b, w = sp.symbols("X Y A b w")
t0=time.time()
al, be = A + 1 - A*X, A + (1-A)*X
p = al - be*Y
dq = ((1-b)*(X+Y) + 2*b*X*Y)/2
reN = p*dq - ((1-X**2)*(1-b+b*Y)*(A+(1-A)*Y) + (1-Y**2)*(1-b+b*X)*be)/2
imN2 = (1-X**2)*(1-Y**2)*((Y-X)*(1-A-b)/2)**2
G = sp.expand(reN**2 + imN2)
PG = sp.Poly(G, X, Y, A, b)
print("G terms", len(PG.terms()), "deg", PG.total_degree(), "degY", sp.Poly(G, Y).degree(), "degX", sp.Poly(G,X).degree())
Gw = sp.Poly(sp.expand(sp.together(G.subs(Y, (al - w)/be))*be**4), w)
c = {j: sp.cancel(Gw.coeff_monomial(w**j)/be**4) for j in range(5)}
for j in range(5):
    print("c",j,"denominator", sp.factor(sp.denom(c[j])))
S2 = (1-X)*(2*A+1-(2*A-1)*X)
odd = sp.cancel(c[3]/S2 + c[2]*al/S2**2 + c[1]*(2*al**2+be**2)/(2*S2**3) + c[0]*al*(2*al**2+3*be**2)/(2*S2**4))
print("even part (c4) factored denom:", sp.factor(sp.denom(c[4])))
print("odd part * S: denom", sp.factor(sp.denom(odd)))
num = sp.Poly(sp.numer(odd), X, A, b)
print("odd numerator terms", len(num.terms()), "degX", sp.Poly(sp.numer(odd), X).degree())
print(time.time()-t0)
