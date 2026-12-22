import numpy as np
from numpy.polynomial import chebyshev as C
def pq(L):
    k=np.linspace(-np.pi,np.pi,L,endpoint=False); X,Y=np.meshgrid(k,k,indexing='ij')
    p=1.5-0.5*(np.cos(X)+np.cos(Y))-0.5*np.cos(X)*np.cos(Y)
    q=(21/32)*(np.sin(X)+1j*np.sin(Y))+(11/32)*(np.sin(X)*np.cos(Y)+1j*np.sin(Y)*np.cos(X))
    return X,Y,p,q
X,Y,p,q=pq(1024)
m=p>1e-12
print("max |(|q|^2-2p)|/p^2 on grid:", np.max(np.abs(np.abs(q[m])**2-2*p[m])/p[m]**2))
print("p range", p.min(), p.max())
def Td(d,x): return C.chebval(x,[0]*d+[1])
for d in [2,3,4]:
    for rho in [0.1,0.05,0.025]:
        mu=rho**2/2
        h=np.stack([rho*q.real,rho*q.imag,p-mu]); nh=np.sqrt((h**2).sum(0))
        F=(Td(d,1+mu)-Td(d,1-p))/(p+mu)
        assert F.min()>0
        a=F*nh; r=a.min()/a.max()
        print(f"d={d} rho={rho}: minF={F.min():.3e}, r/(d^2 rho^2/4)={r/(d*d*rho*rho/4):.5f}")
# Astra counterexample h_eps
for eps in [0.1,0.01,0.001]:
    h0=np.stack([np.sin(X),np.sin(Y),1-np.cos(X)-np.cos(Y)]); a=(1+eps-np.cos(X))*np.sqrt((h0**2).sum(0))
    print(f"eps={eps}: r={a.min()/a.max():.6e}, eps/(3(2+eps))={eps/(3*(2+eps)):.6e}")
# Route B outer radius constants
for R in [2.5,2.65]: print("m3 at",R,(R*R-1)/(R*R+1))
c=21/29-0.004; t=2*c*c-1; print("t>=",t, "1/t=",1/t, "bad const",1/0.004**2, "total",0.037*62500+1/0.037+62500)
print("err coeff", (0.001**4+1.01**4+2.65**4)/6, "m3(1.01)", (1.01**2-1)/(1.01**2+1))
print("0.165328:",66*0.002008+164*2e-4, "rhoQ", (3.2-1/8)*7/8)
import math
C0=64/49*2*math.pi; C1=128/(49*math.pi)*2.4e18
for (a,b) in [(8000,6000),(32.73,192)]:
    K=2*b*(4*a*C0*C1+(a+1)/3*(2*C0)**1.5*C1**0.5+C0**2/6); print(a,b,"K=%.3e c=%.3e"%(K,K**-0.5))
