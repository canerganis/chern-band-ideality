Translated from Turkish (the language of the original model output) by a Claude Sonnet agent, 22 December 2026. Formulas are unchanged.

## 1. Main result

**PROVED**

For fixed \(d\geq 1\) I obtain the following relation.

\[
\boxed{\displaystyle
\liminf_{r_E\to0}\frac{T_E}{\sqrt{r_E}}
\geq \frac{10^{-5}}{d^2}.}
\]

The constant is quite crude. The important side of the proof is the \(d^{-2}\) dependence and the fact that it needs no additional profile or neck hypothesis.

I will solve the problem of the coefficients diverging without assuming that the normalized Hamiltonian has a simple eigenvalue in the limit. The key to this is to use the eigenvector equation of the BP profile at two different orders of accuracy.

I split the proof into two independent parts.

### I. Quantitative bubbling at the level of maps

I will use the following notation.

\[
m(z)=\frac{(2x,2y,|z|^2-1)}{1+|z|^2},
\qquad z=(x,y).
\]

With this choice \(\deg m=-1\). At the outset we can take the degree to be \(-1\) by reflecting one coordinate of the torus. This operation preserves energy, range and gap.

**Map lemma.** Let \(n_j:\mathbb T^2\to S^2\) be smooth, \(\deg n_j=-1\) and \(T_j\to0\). After choosing a subsequence, centers \(p_j\), scales \(\lambda_j\to0\) and target space rotations,

\[
\boxed{
\begin{aligned}
\lambda_j^2&\leq(2\pi+o(1))T_j,\\
\eta_j^2
:=\frac1\pi\int_{B_1}
|n_j(p_j+\lambda_j z)-m(z)|^2\,dz
&\leq(2+o(1))T_j.
\end{aligned}}
\tag{1}
\]

The second inequality is especially important here. Profile convergence merely at order \(o(1)\) will not be enough for the Hamiltonian step.

#### I.1. Qualitative compactness

Let us define.

\[
E(n)=\frac12\int|\nabla n|^2,\qquad
F(n)=n_x-n\times n_y.
\]

Since the degree is \(-1\),

\[
E(n_j)=4\pi(1+T_j),\qquad
\int |F(n_j)|^2=8\pi T_j.
\tag{2}
\]

Let me spell out the small energy compactness argument that will be used here.

Let the energy on a disk be at most \(1\). Call the weak \(W^{1,2}\) limit \(n_*\). Thanks to strong \(L^2\) convergence and (2),

\[
F(n_*)=0.
\]

On almost every suitable inner circle, choosing a subsequence, we obtain uniform convergence of the traces. For this, boundedness of the tangential energy on the circle and one-dimensional compactness are enough.

The area of the cylinder joining the two traces by short geodesics is \(o(1)\). Gluing the two disks with this cylinder,

\[
\int_{B}J(n_j)-\int_{B}J(n_*)
\in4\pi\mathbb Z+o(1),
\]

here \(J(n)=n\cdot(n_x\times n_y)\).

The absolute value of each of the two integrals is at most \(1\). Hence the difference goes to zero. From (2), the local energies also converge and the convergence becomes strong \(W^{1,2}_{\mathrm{loc}}\).

The smoothness of the weak limit also follows from the standard two-dimensional argument. \(F(n_*)=0\) gives, distributionally,

\[
\Delta n_*=2(n_*)_x\times(n_*)_y
\]

The Wente lemma gives continuity, and then the Cauchy–Riemann equation in stereographic coordinates gives smoothness.

Now, so that

\[
\max_p E(n_j;B_{\rho_j}(p))=1
\]

holds, let us choose \(\rho_j\).
If \(\rho_j\) does not go to zero, the compactness above holds on the whole torus. The limit is a conformal map of degree \(-1\) from the torus to the sphere. No such map exists, because a holomorphic or antiholomorphic map of degree one would require an isomorphism.

Hence \(\rho_j\to0\).

Let us rescale at the center that attains the maximum. The energy in every unit disk is at most \(1\), and in the central unit disk it is exactly \(1\). By strong local compactness we obtain a non-constant conformal limit of finite energy in the plane.

As a result of the removable singularity at infinity and degree quantization, the energy of this limit is exactly \(4\pi\). Hence it is a BP map and all the energy goes into this bubble.

Adjusting translation, scale and rotation, where \(Q\) is a fundamental square of side \(2\pi\),

\[
m_j(k)=m\left(\frac{k-p_j}{\lambda_j}\right),
\]

\[
\int_Q|\nabla(n_j-m_j)|^2=o(1)
\tag{3}
\]

we obtain. In addition, there is local \(L^2\) convergence in bubble coordinates.

#### I.2. Fixing the six degrees of freedom

The BP family has three target rotations, two translations and one scale.

Let us choose these six parameters by minimizing the expression

\[
\int_Q|\nabla(n_j-m_j)|^2
\]

in a small fixed neighborhood of the parameters found first. We measure translations at the bubble scale.

Thanks to (3) and the independence of the local parameters of the BP family, the minimum is at an interior point for large \(j\). The parameter changes are \(o(1)\) in rescaled coordinates.

Now

\[
w_j=n_j-m_j,\qquad
\varepsilon_j^2=
\int_Q|\nabla w_j|^2+\lambda_j^2.
\]

In particular \(\varepsilon_j\to0\).

Along a subsequence, let

\[
\frac{\lambda_j}{\varepsilon_j}\to a\in[0,1],
\qquad
\frac{T_j}{\varepsilon_j^2}\to\tau\in[0,\infty]
\tag{4}
\]

First I will examine the case \(\tau<\infty\).

#### I.3. The inner limit and the spectral gap of the sphere

In bubble coordinates,

\[
v_j(z)=\frac{w_j(p_j+\lambda_j z)}{\varepsilon_j}.
\]

The Dirichlet energy is at most \(1\).

The local \(L^2\) norms are also bounded. Indeed, if its average on the unit disk diverged, then dividing \(v_j\) by the norm of this average, we would obtain from the Poincaré inequality a constant unit vector \(b\). But

\[
m\cdot w_j=-\frac12|w_j|^2
\]

and the local convergence \(w_j\to0\) would require

\[
m(z)\cdot b=0
\]

This is impossible.

Thus

\[
v_j\rightharpoonup V
\quad\text{in \(W^{1,2}_{\mathrm{loc}}\)},
\qquad m\cdot V=0.
\]

We can define \(V\), via \(m\), as a tangent vector field on the sphere.

Let us record here that weighted convergence also holds.

\[
\frac1{\varepsilon_j^2}
\int_Q|\nabla m_j|^2|w_j|^2
\longrightarrow 2\int_{S^2}|V|^2.
\tag{5}
\]

For this it is enough to apply Poincaré on dyadic annuli. On the annulus \(2^k<|z|<2^{k+1}\) the RMS norm of \(v_j\) is bounded by \(O(1+k)\). On the other hand

\[
|\nabla m|^2=\frac8{(1+|z|^2)^2}.
\]

Hence the upper bound for the weighted tail is

\[
C\sum_{k\geq K}(1+k)^2 4^{-k}
\]

and it goes to zero uniformly. This argument also shows that \(V\) is \(W^{1,2}\) on the sphere.

Linearizing (2),

\[
D_mV=V_x-V\times m_y-m\times V_y,
\]

\[
\int_{\mathbb R^2}|D_mV|^2\leq8\pi\tau.
\tag{6}
\]

This passage is valid because the quadratic error \(\varepsilon_j v_j\times\partial_yv_j\) goes to zero in local \(L^1\).

The second variation identity on the sphere is of the form

\[
\int_{\mathbb R^2}|D_mV|^2
=
\int_{S^2}
\left(|\nabla^{\rm amb}V|^2-2|V|^2\right)
\tag{7}
\]

Here \(\nabla^{\rm amb}\) is, for \(V\), the \(\mathbb R^3\)-valued derivative. (7) follows directly by expanding (2) to second order on the family

\[
m_t=\frac{m+tV}{|m+tV|}
\]

On the modes

\[
\nabla_{S^2}Y_{\ell q},
\qquad
m\times\nabla_{S^2}Y_{\ell q}
\]

of the tangent vector harmonics, the eigenvalues of the ambient Dirichlet form are \(\ell(\ell+1)\). We can also see this from the Bochner identity. The eigenvalue of the tangential derivative is \(\ell(\ell+1)-1\), and the contribution of the normal component is \(+1\).

The space \(\ell=1\) is exactly the six BP variations above. The first variation of the minimization makes \(V\) orthogonal to this space in the Dirichlet inner product. In this passage, the finite Dirichlet energy of the BP variations controls the contribution outside the expanding disks.

What remains is \(\ell\geq2\). Hence

\[
\int_{S^2}|\nabla^{\rm amb}V|^2
\geq6\int_{S^2}|V|^2.
\]

With (6) and (7),

\[
\boxed{\int_{S^2}|V|^2\leq2\pi\tau.}
\tag{8}
\]

#### I.4. The outer limit and the periodicity of the torus

Now I will show

\[
\boxed{a^2\leq2\pi\tau}
\tag{9}
\]

.

If \(a=0\), it is obvious. Suppose \(a>0\). In this case \(\varepsilon_j=O(\lambda_j)\). The dyadic average control above gives

\[
\|w_j\|_{L^2(Q)}
=O\left(\varepsilon_j(1+|\log\lambda_j|)\right)
=o(1)
\]

. Hence in the outer region \(n_j\to e_3\).

Let us choose coordinates so that the centers come to the origin in the limit. Let us define.

\[
f_j=\frac{w_j-\overline{w_j}}{\varepsilon_j}
\rightharpoonup f
\quad\text{in \(W^{1,2}(Q)\)}.
\]

Away from the origin

\[
\frac{m_j-e_3}{\varepsilon_j}
\longrightarrow a\,b(k),
\qquad
b(k)=\frac{2(k_1,k_2,0)}{|k|^2}.
\]

For the linear operator

\[
D=\partial_1-e_3\times\partial_2
\]

we have \(Db=0\) away from the origin. Therefore, for \(F(n_j)/\varepsilon_j\), the weak \(L^2\) limit is \(Df\) almost everywhere.

\[
\int_Q|Df|^2\leq8\pi\tau.
\tag{10}
\]

On the other hand, since \(n_j\) is periodic, the contributions of opposite edges cancel each other.

\[
\begin{aligned}
\int_Q Df
&=-a\int_{\partial Q}
(\nu_1 I-\nu_2 e_3\times)b\,ds\\
&=-4\pi a e_1.
\end{aligned}
\]

You can compute the last equality directly by using \(Db=0\) to move the boundary to a small circle. On the circle the integrand is \(2e_1/r\).

As a result of Cauchy–Schwarz and \(|Q|=4\pi^2\),

\[
8\pi\tau
\geq\frac{16\pi^2a^2}{4\pi^2}
=4a^2.
\]

This is (9).

#### I.5. Closing the quantitative control

It remains to rule out the possibility \(\tau=0\). Here we use the exact energy expansion with respect to the harmonic BP map.

\[
\begin{aligned}
E(n_j)-E(m_j;Q)
={}&\frac12\int_Q|\nabla w_j|^2\\
&-\frac12\int_Q|\nabla m_j|^2|w_j|^2\\
&+\int_{\partial Q}\partial_\nu m_j\cdot w_j.
\end{aligned}
\tag{11}
\]

Also

\[
E(m_j;Q)=4\pi+O(\lambda_j^2).
\]

For the boundary term

\[
\left|\int_{\partial Q}\partial_\nu m_j\cdot w_j\right|
\leq C\lambda_j\varepsilon_j+C\lambda_j^2.
\tag{12}
\]

Indeed, the \(w_j-\overline{w_j}\) part is controlled by trace-Poincaré. In the constant part,

\[
\int_{\partial Q}\partial_\nu m_j=O(\lambda_j^2)
\]

holds. This last estimate follows from the harmonic equation of the BP map and from the fact that its energy outside the square is \(O(\lambda_j^2)\).

If \(\tau=0\), then by (8) we would have \(V=0\), and by (9) \(a=0\).

Let us divide (11) by \(\varepsilon_j^2\). Using (5) and (12), the contradiction

\[
0=\frac12
\]

arises.

Thus

\[
\varepsilon_j^2=O(T_j).
\]

Finally (8), (9) and

\[
dA_{S^2}=\frac4{(1+|z|^2)^2}\,dz
\geq dz\quad (|z|\leq1)
\]

together give (1). On subsequences with \(\tau=\infty\) both estimates already hold directly.

**The map lemma is proved.**

---

### II. The Hamiltonian step

Here I will use only the two quantitative estimates in (1).

Let us divide the Hamiltonian by \(W\) and subtract the scalar part.

\[
M(z)=\frac{H(p+\lambda z)-H_{33}(p+\lambda z)I}{W}.
\]

I assume that the target rotation is also applied to the Hamiltonian.

Thus

\[
M_{33}=0,\qquad \|M\|_{\rm op}\leq1.
\]

From now on all norms are over \(B_1\). In the \(L^2\) norm I use the measure \(dz/\pi\).

Abbreviations

\[
L=\sqrt2\,d\lambda,\qquad
N=\sup_{B_1}\|M\|_{\rm op}.
\]

By successive application of the Bernstein inequality, with \(P_k\) being the Taylor polynomial of degree \(k\) at the origin,

\[
\boxed{\|M-P_k\|_\infty\leq\frac{L^{k+1}}{(k+1)!}.}
\tag{13}
\]

Indeed, for a unit direction \(u\) the derivative bound is \((d(|u_1|+|u_2|))^{k+1}\). The passage to the matrix norm is done through the Rayleigh quotient of fixed unit vectors.

### II.1. Two finite-dimensional polynomial inequalities

Let us write \(z=tu\), \(u\in S^1\). When needed I identify \(u\) with the horizontal three-dimensional vector.

\[
\Pi_u=uu^T+e_3e_3^T,
\qquad
s(t,u)=\frac{(t^2-1)u-2te_3}{1+t^2}.
\]

Thus \(m(tu),s(t,u)\) is an orthonormal basis of the plane \(\Pi_u\).

For a polynomial matrix \(P\),

\[
R(P)=(I-mm^T)Pm,\qquad
S(P)=s^TPm.
\]

The two inequalities we need are these.

**Quadratic inequality.** If \(\deg P\leq2\), \(P=P^T\), \(P_{33}=0\), then

\[
\boxed{\sup_{t,u}\|P(tu)\Pi_u\|
\leq8000\|R(P)\|_2.}
\tag{14}
\]

**Cubic inequality.** Under the same conditions, if \(\deg P\leq3\), then

\[
\boxed{\|P(0)\|\leq6000\|S(P)\|_2.}
\tag{15}
\]

Here \(|t|\leq1\).

Let me give the algebraic proof of these two inequalities.

For fixed \(u\), let \(v=Ju\), that is, in the horizontal plane, \(u\)'s \(90^\circ\) rotation.

\[
a=u^TPu,\quad b=u^TPe_3,\quad
c=v^TPu,\quad e=v^TPe_3.
\]

All of these are polynomials in \(t\).

Direct multiplication gives that

\[
\begin{aligned}
G(t,u)&=(1+t^2)^2 S(P)\\
&=2t(t^2-1)a+(t^4-6t^2+1)b,\\
K(t,u)&=(1+t^2)v^TPm\\
&=2tc+(t^2-1)e.
\end{aligned}
\tag{16}
\]

First let us look at the mechanism behind the existence of the constants.

If \(G=0\), then

\[
2t(t^2-1)a=-(t^4-6t^2+1)b.
\]

The multiplier polynomials on the right and on the left are coprime. Since \(\deg a,\deg b\leq3\),

\[
a=b=0.
\]

In particular, the compression of \(P(0)\) is zero on all radial planes. This in turn gives \(P(0)=0\).

In the quadratic case, moreover, if \(K=0\) then \(c=e=0\) also follows. The coefficient computation below will show this quantitatively.

#### Explicit computation of the constants

On \([-1,1]\times S^1\) let us use the measure

\[
|t|\,dt\,\frac{d\theta}{2\pi}
\]

. This corresponds to the normalized measure on the disk.

For a univariate, degree at most \(4,6,7\), polynomial \(q\), the absolute value of every coefficient is bounded respectively by

\[
14\|q\|_2,\qquad81\|q\|_2,\qquad172\|q\|_2
\]

.

These numbers can be checked directly from the weighted Gram matrix. The Gram matrices of the even and odd parts are

\[
C_{ij}=\frac1{i+j+\alpha},
\qquad \alpha=1,2.
\]

For size \(n\) the diagonal of the inverse matrix is

\[
(C^{-1})_{ii}
=
\frac1{2i+\alpha}
\left(
\frac{\prod_{j=0}^{n-1}(i+j+\alpha)}
{i!(n-1-i)!}
\right)^2.
\]

The coefficient norms are the square roots of these.

For a trigonometric polynomial of angular degree \(q\), moreover,

\[
\|f\|_\infty\leq\sqrt{2q+1}\|f\|_2.
\]

In the quadratic case the angular degree of \(G,K\) is at most \(4\). From (16),

\[
\|G\|_2\leq4\|R(P)\|_2,\qquad
\|K\|_2\leq2\|R(P)\|_2.
\]

If we normalize \(\|R(P)\|_2=1\), then for every \(u\),

\[
|G_i|\leq1000,\qquad |K_i|\leq100.
\]

The subscripts denote the coefficient of \(t\).

From (16),

\[
\begin{aligned}
b_0&=G_0,&b_2&=G_6,&
b_1&=-G_{\rm odd}(1)/4,\\
a_0&=(b_1-G_1)/2,&
a_1&=(b_2-6b_0-G_2)/2,&
a_2&=(G_5-b_1)/2.
\end{aligned}
\]

Thus

\[
\sum|b_i|\leq2750,\qquad
\sum|a_i|\leq5750,\qquad |a_0|\leq875.
\]

Since the horizontal block of \(P(0)\) is symmetric,

\[
|c_0|\leq\sup_u|a_0(u)|\leq875.
\]

The remaining coefficients are

\[
\begin{aligned}
e_0&=-K_0,& e_2&=K_4,&e_1&=2c_0-K_1,\\
c_1&=(K_2-e_0+e_2)/2,&
c_2&=(K_3-e_1)/2.
\end{aligned}
\]

Hence

\[
\sum |e_i|\leq2050,\qquad
\sum |c_i|\leq2000.
\]

Now

\[
\|P\Pi_u\|_{\rm op}^2
\leq a^2+2b^2+c^2+e^2
<8000^2.
\]

This proves (14).

In the cubic case, if we normalize \(\|S(P)\|_2=1\), since the angular degree is at most \(5\) and the \(t\) degree at most \(7\),

\[
|G_i|\leq4\sqrt{11}\cdot172<2400.
\]

This time

\[
b_0=G_0,\qquad
b_3=G_7,\qquad
b_1=-G_{\rm odd}(1)/4-b_3.
\]

Thus

\[
|b_0|\leq2400,\quad |b_1|\leq4800,\quad
|a_0|=|b_1-G_1|/2\leq3600.
\]

As a result,

\[
\|P(0)\|\leq\sup_u|a_0|+\sup_u|b_0|\leq6000.
\]

(15) is also proved.

### II.2. Determining the quadratic term that can diverge

Let us denote the true eigenvector in bubble coordinates by \(n\).

Since \(Mn=\mu n\) and \(|\mu|\leq N\),

\[
|R(M)|\leq2N|n-m|.
\]

Let us define.

\[
U=\sup_{|t|\leq1,u\in S^1}\|M(tu)\Pi_u\|.
\]

With (13) and (14),

\[
\boxed{
U\leq 8000\left(2N\eta+\frac{L^3}{6}\right)
+\frac{L^3}{6}.}
\tag{17}
\]

From this, I will show that

\[
\boxed{N\leq(1/2+o(1))L^2}
\tag{18}
\]

follows.

Let us take

\[
D_*=\max(N,L^2)
\]

. \(P_2/D_*\) is bounded in a finite-dimensional polynomial space. Moreover, from (17),

\[
\frac{U}{D_*}=o(1).
\]

Hence for every limit polynomial \(Q\),

\[
Q(z)e_3=0,\qquad Q(z)(x,y,0)^T=0.
\tag{19}
\]

All solutions of (19) among symmetric quadratic matrices are

\[
\boxed{
Q(z)=\kappa
\begin{pmatrix}
y^2&-xy&0\\
-xy&x^2&0\\
0&0&0
\end{pmatrix}.}
\tag{20}
\]

We can see this by writing, in the horizontal block,

\[
A_{11}x+A_{12}y=0,\qquad
A_{12}x+A_{22}y=0
\]

. \(A_{12}\) has to be divisible by both \(x\) and \(y\). The degree bound determines the rest.

In particular, in the limit the constant and linear coefficients are zero.

Hence the constant and linear part of \(P_2\) is \(o(D_*)\). The pure quadratic part is at most \(L^2/2\) by Bernstein.

\[
N\leq L^2/2+o(D_*).
\]

This gives (18).

**The solution of the weak point begins here.** When normalized by the gap, the coefficient in (20) can indeed diverge. But this term annihilates both \(m\) and \(s\).

(17) and (18) together give

\[
\boxed{
U\leq(8000+o(1))L^2\eta+
\frac{8001}{6}L^3.}
\tag{21}
\]

### II.3. The second eigenvector equation and fourth order

Now we will use a stronger evaluation than the first eigenvector equation.

For a fixed \(z\),

\[
B=sm^T-ms^T.
\]

This matrix is antisymmetric, \(\|B\|=1\), its image is in the radial plane and

\[
Bm=s.
\]

Since \(n\) is an eigenvector,

\[
(Bn)^TMn=0.
\]

Thus

\[
\begin{aligned}
|S(M)|
&=|(Bm)^TMm-(Bn)^TMn|\\
&\leq 2\|M\Pi_u\||m-n|.
\end{aligned}
\]

In the last inequality it was used that \(B(m-n)\) and \(Bn\) are in the radial plane.

Therefore

\[
\|S(M)\|_2\leq2U\eta.
\tag{22}
\]

Let us apply (15) to the cubic Taylor polynomial. \(M(0)=P_3(0)\) holds exactly.

\[
\begin{aligned}
\|M(0)\|
&\leq6000\|S(P_3)\|_2\\
&\leq6000\left(2U\eta+\frac{L^4}{24}\right).
\end{aligned}
\]

The spectral width at the center is at most \(2\|M(0)\|\). The global minimum gap cannot be larger than this.

As a result,

\[
\boxed{
r_E\leq12000\left[
(16000+o(1))L^2\eta^2+
\frac{8001}{3}L^3\eta+
\frac{L^4}{24}
\right].}
\tag{23}
\]

This is the main inequality of the Hamiltonian step.

Notice that in no limit polynomial was a simple eigenvalue, a strict gap at infinity, or the cubic part being scalar assumed.

### II.4. Obtaining the result

From (1),

\[
L\leq(2\sqrt{\pi}+o(1))d\sqrt{T_E},
\qquad
\eta\leq(\sqrt2+o(1))\sqrt{T_E}.
\]

If we substitute these into (23) and use \(d\geq1\),

\[
\begin{aligned}
r_E
&\leq12000\left[
16000\cdot8\pi
+\frac{8001}{3}\,8\pi^{3/2}\sqrt2
+\frac{2\pi^2}{3}
+o(1)
\right]d^4T_E^2\\
&\leq(7\cdot10^9+o(1))d^4T_E^2.
\end{aligned}
\]

Hence

\[
\boxed{
\liminf_{r_E\to0}
\frac{T_E}{\sqrt{r_E}}
\geq
\frac{1}{\sqrt{7\cdot10^9}\,d^2}
>
\frac{10^{-5}}{d^2}.}
\]

On subsequences where \(T_E\to0\) does not hold, the result is already obvious.

**The proof of the theorem is complete.**

### On the expected exponent and the constant

Together with the family \(H=-hh^T\) you gave, the result shows that the scale

\[
T_E=\Theta(\sqrt{r_E})
\]

is sharp, at least for \(d\geq2\).

The Hamiltonian estimate that the proof provides, in more general form, is

\[
r_E\lesssim
d^2\lambda^2 T_E+
d^3\lambda^3\sqrt{T_E}+
d^4\lambda^4.
\tag{24}
\]

Hence there is no need to separately prove the direct claim \(r_E\lesssim d^4\lambda^4\).

The \(d^{-2}\) dependence was obtained. I do not prove here that this is optimal in terms of range, or the optimal numerical constant.

---

## 2. Side question A: Non-strict bottom gap

**PROVED**

In fact the following slightly stronger statement holds.

**Lemma.** Let \(P:\mathbb R^2\to\operatorname{Sym}_3(\mathbb R)\) be a polynomial matrix of degree at most two. Let \(e_3\) be a weak bottom eigenvector in every direction in its leading quadratic part.

Let us assume the following.

- The bottom eigenvalue is simple except at isolated points.
- A continuous unit bottom eigenvector \(n\) exists over the whole plane.
- \(n(x)\to e_3\) at infinity.

Then

\[
-e_3\notin n(\mathbb R^2),
\qquad \deg n=0.
\]

### Proof

Subtracting the scalar part, let us write

\[
P(x)=
\begin{pmatrix}
A(x)&b(x)\\
b(x)^T&0
\end{pmatrix}
\]

.

The assumption on the leading quadratic part gives

\[
A_2(u)\succeq0,\qquad b_2(u)=0
\]

. In particular \(b\) is affine.

Suppose that at a point \(x_0\) we have \(n(x_0)=-e_3\).

Then

\[
b(x_0)=0,\qquad A(x_0)\succeq0.
\tag{25}
\]

First let us look at the case \(b\not\equiv0\).

Let \(b(x_0+tu)=tq\) and \(q\neq0\) hold for a \(u\) that we choose.

\(n_3(x_0)=-1\) and in both directions \(n_3\to1\) at infinity. By continuity

\[
t_-<0<t_+
\]

exist and

\[
n_3(x_0+t_\pm u)=0.
\]

At these two points the eigenvector is horizontal. The third component of the eigenvector equation gives

\[
q\cdot n_{\rm hor}=0
\]

.

Since the horizontal plane is two-dimensional, both eigenvectors are on the same fixed horizontal line. Let us call the unit vector of this line \(w\).

Since \(t_\pm q\neq0\), at both points also

\[
\lambda_{\min}(P)<0.
\]

This is because the Rayleigh value of \(e_3\) is zero and \(e_3\) is not an eigenvector.

Hence

\[
w^TA(x_0+t_\pm u)w<0.
\]

But

\[
f(t)=w^TA(x_0+tu)w
\]

is a convex polynomial with quadratic coefficient \(w^TA_2(u)w\geq0\).

Since \(t_-<0<t_+\),

\[
f(0)<0.
\]

This contradicts (25).

Now let \(b\equiv0\). The matrix is block diagonal. In the simple bottom region the eigenvector is either completely horizontal or \(\pm e_3\). Removing isolated points from the plane does not destroy connectedness. Because of the condition at infinity and continuity, \(n\equiv e_3\).

The proof is complete.

### The continuous extension assumption is really necessary

Let us take this example.

\[
P(x,y)=
\begin{pmatrix}
r^2&0&x\\
0&r^2&y\\
x&y&0
\end{pmatrix},
\qquad r^2=x^2+y^2.
\]

- In the leading quadratic part \(e_3\) is strict bottom.
- The bottom is simple away from the origin.
- There is a triple degeneracy at the origin.

The limit of the bottom eigenvector as one approaches the origin, depending on the choice of sign, is

\[
\frac1{\sqrt2}(-\cos\theta,-\sin\theta,1)
\]

. There is no continuous extension. Hence we cannot directly assign a spherical degree to this profile.

Moreover, if we remove the isolated touching condition and also leave the leading part non-strict, the bottom space of the example

\[
P=(-y,x,0)^T(-y,x,0)
\]

in (20) contains the BP profile. The lower eigenspace is degenerate everywhere and the degree zero conclusion no longer holds.

This also shows why relying on the gap of the limit profile in the main proof is dangerous.

---

## 3. Side question B: Middle eigenvector

**PROVED**

It is impossible for degree \(1,2,3\). In general there is a stronger algebraic-topological bound.

\[
\boxed{\deg_{\rm poly}P\geq4|\deg n_{\rm mid}|.}
\]

Moreover, equality can be attained for degree four.

### Proof

Let us call the polynomial degree of \(P\) \(m\), and the middle eigenvector \(n\).

With a fixed target rotation we can take

\[
n(x)\longrightarrow e_3
\qquad (|x|\to\infty)
\]

.

Since the plane is contractible and the three eigenvalues are distinct at every point, there are global continuous unit choices \(u_+,u_-\) for the upper and lower eigenvectors.

These form an orthonormal frame of \(n^\perp\).

Now let us define the complex polynomial.

\[
\boxed{
Z(x,y)=P_{11}-P_{22}+2iP_{12}.}
\tag{26}
\]

Also

\[
z_\pm=(u_\pm)_1+i(u_\pm)_2,
\]

\[
\alpha=\lambda_3-\lambda_2>0,\qquad
\beta=\lambda_2-\lambda_1>0.
\]

Since the spectral decomposition gives

\[
P-\lambda_2I
=\alpha u_+u_+^T-\beta u_-u_-^T
\]

we have

\[
Z=\alpha z_+^2-\beta z_-^2.
\tag{27}
\]

### III.1. The winding number of \(Z\) on a large circle

On a sufficiently large circle \(C_R\) we have \(n_3>0\).

Hence the orthogonal projection from \(n^\perp\) to the horizontal plane is an isomorphism. In particular

\[
z_+\neq0,\qquad z_-\neq0,\qquad
z_-/z_+\notin\mathbb R.
\]

Let us write (27) in the form

\[
Z=z_+^2\left[
\alpha-\beta\left(\frac{z_-}{z_+}\right)^2
\right]
\]

.

The expression inside the square brackets cannot reach the negative real axis or zero.

Indeed, if the square of a non-real complex number is real, then the number itself is purely imaginary. In this case the inside of the brackets is positive.

The winding number of this factor is zero. Thus

\[
\operatorname{wind}_{C_R}Z
=2\operatorname{wind}_{C_R}z_+.
\tag{28}
\]

### III.2. Euler number

Compactifying the plane with a single point at infinity, we obtain

\[
n:S^2\to S^2
\]

.

The vector bundle \(n^\perp\) is

\[
n^\perp\simeq n^*TS^2.
\]

For this reason the Euler number is

\[
\langle e(n^\perp),[S^2]\rangle
=2\deg n.
\]

On the inner disk \(u_+,u_-\) give a trivialization. On the outer disk, since \(n_3>0\), the horizontal projection gives a trivialization.

The winding number of the transition function between the two trivializations is, up to sign convention, the winding number of \(z_+\).

Hence

\[
|\operatorname{wind}_{C_R}z_+|
=2|\deg n|.
\]

With (28),

\[
\boxed{
|\operatorname{wind}_{C_R}Z|
=4|\deg n|.}
\tag{29}
\]

Here I used \(e(n^\perp)=2\deg n\) in the standard mathematical Euler number convention. Using \(\deg n\) as the Euler invariant normalized in physics does not change the result.

### III.3. Polynomial degree bound

\(Z\) is, in \(x,y\), a complex polynomial of degree at most \(m\).

Putting \(x=R\cos\theta,\ y=R\sin\theta\),

\[
Z|_{C_R}=\sum_{k=-m}^{m}c_k e^{ik\theta}.
\]

We had shown that it is not zero on the large circle.

If we write \(\zeta=e^{i\theta}\), then \(\zeta^m Z\) is an ordinary polynomial of degree at most \(2m\). The result of the argument principle is

\[
-m\leq\operatorname{wind}_{C_R}Z\leq m.
\]

With (29),

\[
\boxed{m\geq4|\deg n|.}
\]

Hence for a degree-one middle eigenvector a cubic profile is also not enough.

### III.4. Sharp quartic construction

Now

\[
\begin{aligned}
h&=(2x,2y,1-x^2-y^2),\\
A&=(1-x^2+y^2,-2xy,-2x),\\
B&=(-2xy,1+x^2-y^2,-2y).
\end{aligned}
\]

By direct computation

\[
A\cdot B=A\cdot h=B\cdot h=0,
\]

\[
|A|=|B|=|h|=1+x^2+y^2.
\]

Let us take this quartic Hamiltonian.

\[
\boxed{P=AA^T-BB^T.}
\]

Its eigenvalues are

\[
-(1+r^2)^2,\qquad0,\qquad(1+r^2)^2.
\]

The middle eigenvector is

\[
n=\frac{h}{1+r^2}
\]

. Both gaps are at least \(1\) everywhere, the limit at infinity is \(-e_3\) and the degree is \(+1\).

Hence the minimal polynomial degree is exactly four.

---

## Conclusion

| Problem | Result |
|---|---|
| Bottom band, finite range | \(\displaystyle\liminf T_E/\sqrt{r_E}\geq10^{-5}/d^2\) |
| Quadratic weak bottom profile | Degree zero under continuous eigenvector extension and isolated touching |
| Middle band, polynomial profile | \(\deg_{\rm poly}P\geq4|\deg n|\) |
| Middle band, degree four | An explicit and everywhere gapped example exists |

In my view the most important new step in the main result is the double projection argument between (17) and (23). It determines the exact form of the quadratic term that can diverge and eliminates it from the radial plane. Thus the spectral degeneracy in the limit does not prevent the fourth-order control of the Hamiltonian.

I did all the computations on paper. I did not run commands and did not change files. The proof has not yet passed independent review or Lean verification.
