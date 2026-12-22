Translated from Turkish (the language of the original model output) by a Claude Sonnet agent, 22 December 2026. Formulas are unchanged.

PROVED

In fact a stronger result holds. For the given lift, **\(n(x,y)\) cannot take the value \(-e_3\) at any point.**

## Proof

Let us write the matrix in block form.

\[
P(z)=
\begin{pmatrix}
A(z)&v(z)\\
v(z)^T&c(z)
\end{pmatrix},
\qquad z=(x,y).
\]

Here \(A(z)\) is a symmetric \(2\times2\) matrix. By (b), \(v(z)=Bz+b\) is an affine function.

For a contradiction, suppose that at a point \(z_0\)

\[
n(z_0)=-e_3
\]

. From the eigenvector equation we get \(v(z_0)=0\). Hence

\[
v(z_0+h)=Bh.
\]

**Case 1. \(B\) singular.**

Let us choose a nonzero \(h\in\ker B\). Since for all \(t\in\mathbb R\) we have \(v(z_0+th)=0\), \(e_3\) is an eigenvector along this line.

Since the smallest eigenvalue is simple,

\[
n_3(z_0+th)\in\{-1,0,1\}.
\]

By continuity this function is constant. Yet at \(t=0\) it is \(-1\), and its limit at infinity is \(+1\). Contradiction.

**Case 2. \(B\) invertible.**

Let us choose, for the matrix \(A(z_0)\), an orthonormal eigenvector basis \(u,w\). Let us consider the following line.

\[
z(t)=z_0+tB^{-1}u,\qquad t\in\mathbb R.
\]

On this line \(v(z(t))=tu\). Hence in the basis \((u,w,e_3)\) the matrix is of the form

\[
P(z(t))=
\begin{pmatrix}
a(t)&f(t)&t\\
f(t)&g(t)&0\\
t&0&c(t)
\end{pmatrix}
\]

. Here the critical observation is

\[
f(t)=w^TA(z(t))u,\qquad
\deg f\leq2,\qquad f(0)=0.
\]

The last equality is a result of the choice of \(u,w\).

Now let us write \(N(t)=n(z(t))\). By our assumption and the boundary condition at infinity,

\[
N_3(0)=-1,\qquad
\lim_{t\to\pm\infty}N_3(t)=+1.
\]

By the intermediate value theorem there are two distinct points.

\[
t_-<0<t_+,\qquad N_3(t_-)=N_3(t_+)=0.
\]

Suppose that for some \(t\neq0\) we have \(N_3(t)=0\). The third row of the eigenvector equation gives

\[
tN_u(t)=0
\]

. Hence \(N_u(t)=0\) and, from unit length, \(N(t)=\pm w\). The first row, on the other hand, gives

\[
f(t)N_w(t)=0
\]

so \(f(t)=0\).

Thus

\[
\boxed{f(t_-)=f(0)=f(t_+)=0.}
\]

Since a polynomial of degree at most two has three distinct roots,

\[
f\equiv0.
\]

But in this case \(w\) is an eigenvector of the matrix \(P(z(t))\) **along the whole line**.

Since the smallest eigenvalue is simple, for every \(t\)

\[
|\langle N(t),w\rangle|\in\{0,1\}.
\]

This continuous function is zero at \(t=0\). Hence it is identically zero. This contradicts the result \(N(t_\pm)=\pm w\).

In both cases we obtained a contradiction. Hence

\[
-e_3\notin n(S^2).
\]

Since \(S^2\setminus\{-e_3\}\) is contractible, \(n\) is null-homotopic. As a result

\[
\boxed{\deg n=0.}\qquad\square
\]

## Conclusion and your partial findings

- **Your affine \(v\) observation is correct.** The proof also covers the singular case without needing a genericity assumption.
- **A sign change on a single ray is possible.** The obstruction in the proof is the sign changing on both opposite rays of a specially chosen line. The choice of eigenbasis at the center provides the third root.
- **Your half-ellipse argument** is correct under the assumptions of transverse intersections and a non-degenerate closing diameter. In the general case the intersections must be counted with mod 2 multiplicities.
- **There is no need** for additional assumptions such as **rotational symmetry and equality of the upper two eigenvalues**. In fact there is not even a need for the number \(1\) in the uniform gap condition. Simplicity of the smallest eigenvalue at every finite point is enough.

Together with the degree-four example you gave and the exclusion of odd degrees,

\[
\boxed{m_{\min}=4.}
\]

Hence, if the relation \(T\sim(\mathrm{gap}/\mathrm{width})^{2/m}\) you stated is valid, the minimal degree in this profile class gives **square-root scaling**.
