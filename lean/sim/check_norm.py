"""Numeric check of the normalisation of J(A,b) = int_{[-pi,pi]^2} |d_z(q_b/p_A)|^2 d^2k,
d_z = (d_x - i d_y)/2, by finite differences and a midpoint rule. Not part of any proof."""
import numpy as np
def J(A, b, n=1200, dz=True):
    g = -np.pi + (np.arange(n) + 0.5) * 2*np.pi/n
    x, y = np.meshgrid(g, g, indexing="ij")
    def f(x, y):
        p = (A+1) - A*(np.cos(x)+np.cos(y)) - (1-A)*np.cos(x)*np.cos(y)
        q = (1-b)*(np.sin(x)+1j*np.sin(y)) + b*(np.sin(x)*np.cos(y)+1j*np.sin(y)*np.cos(x))
        return q/p
    e = 1e-5
    fx = (f(x+e, y) - f(x-e, y))/(2*e); fy = (f(x, y+e) - f(x, y-e))/(2*e)
    d = (fx - 1j*fy)/2 if dz else (fx + 1j*fy)/2
    return np.sum(np.abs(d)**2) * (2*np.pi/n)**2
L = lambda t: np.arctan(np.sqrt(t))/np.sqrt(t) if t > 0 else np.arctanh(np.sqrt(-t))/np.sqrt(-t)
def closed(A, b):
    t = 2*A-1; l = L(t); d = t**2
    j0 = ((20*A**4-24*A**3+9*A**2-2*A+2)/(12*A) - 2*A*(A-1)**2*l)/d
    j1 = (2*(4*A**3-7*A**2+3*A-1)/(3*A) - 4*A*(A-1)*l)/d
    j2 = (2*(3*A**2-2*A+1)/(3*A) + 4*A*(A-1)*l)/d
    return j0 + j1*b + j2*b*b
for A, b in [(0.5, 0.0), (0.3, 0.4), (2.0, 1.0)]:
    ref = 23/40 if A == 0.5 else closed(A, b)
    print(A, b, "J/pi dz:", J(A, b)/np.pi, " dzbar:", J(A, b, dz=False)/np.pi, " closed:", ref)
