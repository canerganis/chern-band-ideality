"""Restart the range two local search from a saved Hamiltonian and SAVE THE BEST accepted point.
usage: python e3_polish.py in.pt r0 L seconds lr out.pt"""
import sys, math, time, torch
torch.set_default_dtype(torch.float64)
f,r0,L,SEC,LR,out=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5]),sys.argv[6]
d=2;k1=torch.arange(L)*2*math.pi/L;KX,KY=torch.meshgrid(k1,k1,indexing='ij')
Rs=[(a,c) for a in range(-d,d+1) for c in range(-d,d+1) if (a>0) or (a==0 and c>0)]
co=torch.stack([torch.cos(a*KX+c*KY) for a,c in Rs]);si=torch.stack([torch.sin(a*KX+c*KY) for a,c in Rs])
P=[x.detach().clone().requires_grad_() for x in torch.load(f)]
sym=lambda M:(M+M.transpose(-1,-2))/2
def meas():
    H=sym(P[0])+torch.einsum('rxy,rij->xyij',co,sym(P[1]))+torch.einsum('rxy,rij->xyij',si,sym(P[2]))
    w,V=torch.linalg.eigh(H);n=V[...,:,0]
    def g(s): return ((1-(n*torch.roll(n,-s,0)).sum(-1)**2).sum()+(1-(n*torch.roll(n,-s,1)).sum(-1)**2).sum())/s**2
    return (4*g(1)-g(2))/3/(8*math.pi)-1,(w[...,1]-w[...,0]).min()/(w[...,2].max()-w[...,0].min())
opt=torch.optim.Adam(P,lr=LR);t0=time.time();best=(9,0);it=0
while time.time()-t0<SEC:
    fr=(time.time()-t0)/SEC
    for g in opt.param_groups: g['lr']=LR*(1-fr)+1e-7
    T,r=meas()
    if r.item()>=0.99*r0 and T.item()/math.sqrt(r.item())<best[0]: best=(T.item()/math.sqrt(r.item()),r.item(),T.item());ck=[p.detach().clone() for p in P]
    loss=T+300*torch.relu(1-r/r0)**2+3*torch.relu(r/r0-1)**2*T.detach()
    opt.zero_grad();loss.backward();opt.step();it+=1
torch.save(ck,out);print(out,'steps',it,'best T/sqrt(r)=%.4f r=%.6f T=%.6f'%best)
