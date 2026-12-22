"""Independent check of the saved range two local search Hamiltonians.
Gap: grid minimum minus a Lipschitz margin 2*K*dist, K >= sup|grad H|_op from the Fourier coefficients.
Energy: |d_i n|^2 = sum_m <m|d_iH|0>^2/(E_m-E_0)^2 (no finite differences). Degree: solid angle sum, orientability on both cycles.
usage: python e3_certify.py e3_best_models.json r0.04|r0.01 N"""
import sys, math, json, torch
torch.set_default_dtype(torch.float64)
f=sys.argv[2]; d=2; N=int(sys.argv[3])
_m=json.load(open(sys.argv[1]))['models'][f]; C0,C,S=[torch.tensor(_m[x]) for x in ('C0','C','S')]
sym=lambda M:(M+M.transpose(-1,-2))/2
C0,C,S=sym(C0),sym(C),sym(S)
Rs=[(a,c) for a in range(-d,d+1) for c in range(-d,d+1) if (a>0) or (a==0 and c>0)]
op=lambda M: torch.linalg.matrix_norm(M,2)
# |H(k)-H(k')|_op <= sum_R |R| sqrt(|C|^2+|S|^2) |k-k'|
K=sum(math.hypot(*R)*math.sqrt(op(C[i]).item()**2+op(S[i]).item()**2) for i,R in enumerate(Rs))
k=torch.arange(N)*2*math.pi/N
rows=[];gmin=1e9;lmin=1e9;lmax=-1e9;E=0.0
for ch in torch.split(k,64):
    X,Y=torch.meshgrid(ch,k,indexing='ij')
    H=C0.expand(X.shape+(3,3)).clone();Hx=torch.zeros_like(H);Hy=torch.zeros_like(H)
    for i,(a,c) in enumerate(Rs):
        t=a*X+c*Y;co=torch.cos(t)[...,None,None];si=torch.sin(t)[...,None,None]
        H+=co*C[i]+si*S[i];D=-si*C[i]+co*S[i];Hx+=a*D;Hy+=c*D
    w,V=torch.linalg.eigh(H);n=V[...,:,0]
    gmin=min(gmin,(w[...,1]-w[...,0]).min().item());lmin=min(lmin,w[...,0].min().item());lmax=max(lmax,w[...,2].max().item())
    for G in (Hx,Hy):
        v=torch.einsum('...im,...ij,...j->...m',V,G,n)
        E+=((v[...,1]/(w[...,1]-w[...,0]))**2+(v[...,2]/(w[...,2]-w[...,0]))**2).sum().item()
    rows.append(n)
T=E*(2*math.pi/N)**2/(8*math.pi)-1
n=torch.cat(rows)
s=torch.ones(N);
sg=torch.sign((n[0,1:]*n[0,:-1]).sum(-1));n[0,1:]*=torch.cumprod(sg,0)[:,None]
sg=torch.sign((n[1:]*n[:-1]).sum(-1));n[1:]*=torch.cumprod(sg,0)[...,None]
ox=(n*torch.roll(n,-1,0)).sum(-1);oy=(n*torch.roll(n,-1,1)).sum(-1)
a=n;b=torch.roll(n,-1,0);c=torch.roll(b,-1,1);e=torch.roll(n,-1,1)
def tri(p,q,r): return 2*torch.atan2((p*torch.linalg.cross(q,r)).sum(-1),1+(p*q).sum(-1)+(q*r).sum(-1)+(r*p).sum(-1))
deg=((tri(a,b,c)+tri(a,c,e)).sum()/(4*math.pi)).item()
W=lmax-lmin;h=2*math.pi/N;m=h/math.sqrt(2)
# branch and bound for min gap and for the width: subdivide only the cells that can matter
def ev(p):
    out=[]
    for q in torch.split(p,200000):
        H=C0.expand(len(q),3,3).clone()
        for i,(a_,c_) in enumerate(Rs):
            t=a_*q[:,0]+c_*q[:,1];H+=torch.cos(t)[:,None,None]*C[i]+torch.sin(t)[:,None,None]*S[i]
        out.append(torch.linalg.eigvalsh(H))
    return torch.cat(out)
def bb(fun,lip,tol):
    M=256;hh=2*math.pi/M;g=(torch.arange(M)+.5)*hh;p=torch.cartesian_prod(g,g);best=1e9
    while True:
        v=fun(ev(p));best=min(best,v.min().item());lo=v-lip*hh/math.sqrt(2);keep=lo<best-tol
        if not keep.any(): return best-tol,best
        q=p[keep];hh/=2;o=torch.tensor([[1,1],[1,-1],[-1,1],[-1,-1]])*hh/2;p=(q[:,None]+o).reshape(-1,2)
glow,gbest=bb(lambda w:w[:,1]-w[:,0],2*K,1e-2*gmin)
wl=bb(lambda w:w[:,0],K,5e-3*W)[0];wh=-bb(lambda w:-w[:,2],K,5e-3*W)[0];Wup=wh-wl
print(f"{f} N={N} T_E={T:.6f} r_grid={gmin/W:.6f} r_lower={glow/Wup:.6f} r_upper={gmin/W:.6f} T/sqrt(r_grid)={T/math.sqrt(gmin/W):.4f} T/sqrt(r_lower)={(T/math.sqrt(glow/Wup)) if glow>0 else float('nan'):.4f} deg={deg:+.6f} min_overlap={min(ox.min().item(),oy.min().item()):.5f} K/W={K/W:.3f} max_turn_rad<={K*(2*math.pi/N)/math.sqrt(2)/glow:.3f}")
