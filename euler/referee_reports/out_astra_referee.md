Translated from Turkish (the language of the original model output) by a Claude Sonnet agent, 22 December 2026. Formulas are unchanged.

CORRECT MODULO STEP 1

**I found no fatal error or mathematical gap in Steps 2–4.** The bootstrap closes, the constants can be chosen universal and the three-radius argument is correct.

More importantly, **the \(L^2\) closeness on the disk only that you propose is also sufficient.** For this one has to rebuild Step 4(ii) while changing the middle radius. I give the proof of this below.

## 1. Step 2: Normalization and Bernstein

**PASS.**

Let us denote the initial eigenvalues by \(\lambda_j^{\rm orig}\). After the constant shift

\[
c=\frac{\max_k\lambda_3^{\rm orig}(k)+
\min_k\lambda_1^{\rm orig}(k)}2
\]

we have \(\|H-cI\|_\infty\le W/2\). Then, as a result of the shift that zeroes the \(33\) component,

\[
H_{33}=0,\qquad \|H\|_\infty\le W.
\]

Both shifts preserve the eigenvectors and the pointwise eigenvalue differences.

**MINOR 1.** After the second shift we cannot say in general that \(\|H\|\le W/2\). Neon has already used the correct bound \(W\). Also, \(W\) must be retained as the bandwidth of the initial Hamiltonian.

For every fixed unit \(a\in\mathbb R^3\), \(a^THa\) is a trigonometric polynomial of degree at most \(d\) in each coordinate. Applying the one-variable Bernstein inequality successively,

\[
\|\partial^\beta(a^THa)\|_\infty
\le d^{|\beta|}W.
\]

Taking the supremum via the operator norm of symmetric matrices,

\[
\|\nabla^mH\|_\infty\le C_m d^mW.
\]

Hence both the second-order and the fourth-order Taylor remainders are valid. No assumption \(d\lambda\ll1\) is needed here.

## 2. Step 3: Line-by-line audit of the bootstrap

My abbreviations are

\[
E=d^2\lambda^2W,\qquad
D_R=\fint_{S^1}|\delta(RX)|^2\,d\theta,
\qquad \rho=R_0.
\]

### (i) Control of \(v_0\): PASS

Pointwise,

\[
\|H-\lambda_1I\|_{\rm op}
=\lambda_3-\lambda_1\le M.
\]

This equality is exact. Also, since \(H_{33}=0\), by the Rayleigh principle

\[
\lambda_1\le0\le\lambda_3,
\qquad \|H\|_{\rm op}\le M
\]

holds on the whole of the local ball.

Projecting onto the first two components gives

\[
|v|\le M|e_3-n|.
\]

The linear term in the Taylor expansion vanishes in the circle average. By the triangle inequality and Cauchy-Schwarz,

\[
|v_0|\le M(2\rho+\sqrt{D_\rho})+CE.
\]

Correct.

### (ii) Minimum eigenvalue of \(B_0\): PASS

\[
-\lambda_1
=(e_3-n)^T(H-\lambda_1I)(e_3-n)
\le M|e_3-n|^2.
\]

Hence for every **fixed** unit \(e\in\mathbb R^2\),

\[
e^TB_0e\ge
-M(8\rho^2+2D_\rho)-CE.
\]

Taking the minimum over \(e\) after averaging is legitimate. There is no erroneous interchange between the eigenvalue and the average.

### (iii) Trace control: PASS

Let us write \(U(\theta)=(u(\theta),0)\). On the unit circle

\[
U^THU\le \lambda_1+M|\delta|^2
\le M|\delta|^2.
\]

That the linear Taylor term vanishes here is especially correct, because

\[
U(\theta+\pi)=-U(\theta),\qquad
H_1(-X)=-H_1(X).
\]

Thus the linear part of the integrand is an odd function.

Also \(\langle uu^T\rangle=I_2/2\), hence

\[
\frac12\operatorname{Tr} B_0\le MD_1+CE.
\]

Combining with (ii),

\[
\|B_0\|\le M(8\rho^2+2D_\rho+2D_1)+CE.
\]

From the block matrix norm,

\[
\boxed{
\|H_0\|\le
M(2\rho+8\rho^2+\sqrt{D_\rho}+2D_\rho+2D_1)+CE.
}
\]

Neon's coefficient \(3\rho\) is valid, because \(\rho<1/10\).

### (iv) Control of the linear term: PASS

This is the most delicate part of the bootstrap. Let \(L(X)=H_1(X)\) and

\[
H_\pm=H_0\pm\lambda L(X)+O(E)
\]

The same quadratic form can be used at two antipodal points, because the standard eigenvectors are negatives of each other. Hence

\[
\begin{aligned}
-2\|H_0\|-CE
&\le U^T(H_++H_-)U\\
&\le 2\|H_0\|
-\lambda\big(\mu_{\max}(L)-\mu_{\min}(L)\big)\\
&\quad+M(|\delta(X)|^2+|\delta(-X)|^2)+CE.
\end{aligned}
\]

The critical detail is that \(L_{33}(X)=0\). Thanks to this,

\[
\mu_{\min}(L)\le0\le\mu_{\max}(L)
\]

and hence the spectral width controls the operator norm.

We can also prove the norm equivalence explicitly. From linearity,

\[
L(Y)=2\fint_{S^1}(Y\cdot X)L(X)\,d\theta.
\]

Therefore

\[
\sup_{|Y|=1}\|L(Y)\|
\le2\fint_{S^1}\|L(X)\|\,d\theta.
\]

As a result,

\[
\boxed{\lambda\|H_1\|
\le8\|H_0\|+4MD_1+CE.}
\]

In particular one can take \(C_a=8\). This constant has no dependence on \(\rho,\lambda,M,d\).

### (v) Closing of the bootstrap: PASS

The first-order Taylor expansion on the whole ball gives

\[
M\le2\|H_0\|+8\lambda\|H_1\|+CE
\]

Inserting the explicit coefficients above,

\[
M\le
\left[
66(2\rho+8\rho^2+\sqrt{D_\rho}+2D_\rho)
+164D_1
\right]M+CE.
\]

For example, \(\rho=10^{-3}\) can be chosen. The part independent of \(T_E\) is

\[
66(2\rho+8\rho^2)=0.132528.
\]

Then, using \(D_\rho,D_1=O(T_E)\), the total coefficient can be brought below \(1/2\).

Thus

\[
\boxed{M\le Cd^2\lambda^2W.}
\]

There is no hidden circularity. Even if \(C(\rho)\) is very large, since \(\rho\) is fixed first, it only shrinks the required \(\varepsilon_0\).

## 3. Step 4: The radial identity and the three radii

### (i) Eigenvalues of \(Q\): PASS

Let us use the following notation.

\[
t=\cos(2\alpha),\qquad
p=\sin^2\alpha\sin^2\psi.
\]

Then

\[
\operatorname{Tr}Q=t+p,\qquad \det Q=-p.
\]

In the case \(t>0\),

\[
\mu_+\ge t,\qquad
\mu_-=-\frac p{\mu_+}\ge-\frac pt.
\]

The signs are correct.

Also, the critical geometric inequality in the question comes directly from orthogonal projection. For \(U_\perp=(u^\perp,0)\),

\[
p=|U_\perp\cdot n|^2
=|U_\perp\cdot\delta|^2
\le|\delta|^2,
\]

because \(U_\perp\cdot n_{\rm std}=0\).

This inequality holds at all radii.

**MINOR 2.** At the poles \(\hat w\) may be undefined. Any horizontal unit vector can be chosen there. Since \(p=0\), the result does not change.

### (ii) Inner and outer radii: PASS

For the standard profile,

\[
|\cos\alpha_{\rm std}(\rho)|>\frac{99}{101},
\qquad
|\cos\alpha_{\rm std}(3)|=\frac45.
\]

Hence on the good set, when \(|\delta|\le1/20\),

\[
|\cos\alpha|\ge\frac34,\qquad
t\ge2(3/4)^2-1=\frac18.
\]

Thus

\[
u^TBu\ge\frac{\Delta}{8}-8M|\delta|^2.
\]

The normalized measure of the bad set is at most \(400D_R\). There \(u^TBu\ge-M\).

In fact, using \(\Delta\le M\), the two sets can be combined into a single pointwise inequality.

\[
u^TBu\ge\frac{\Delta}{8}-450M|\delta|^2.
\]

The result is

\[
I(R\lambda)\ge\frac{\Delta}{8}-450MD_R,
\qquad R\in\{\rho,3\}.
\]

### (iii) Middle radius: PASS

On \(R=1\), \(n_3=\delta_3\). Hence

\[
\lambda_1\le-\Delta(1-\delta_3^2).
\]

From this,

\[
u^TBu\le-\Delta+(\Delta+M)|\delta|^2
\]

and one obtains

\[
\boxed{I(\lambda)\le-\Delta+2MD_1}
\]

In this step not even the bad set splitting is needed.

### (iv) Final algebra: PASS

The odd-degree Taylor terms vanish completely by symmetry. Using the positive affine weights that you gave,

\[
\frac98\Delta
\le Cd^4W\lambda^4+
CM(D_\rho+D_1+D_3).
\]

This is slightly cleaner than the \(1-O(T_E)\) form that Neon wrote.

With the bootstrap result,

\[
\boxed{
\Delta\le C_1d^4W\lambda^4+
C_2d^2W\lambda^2T_E.
}
\]

Finally, thanks to \(\lambda^2\le C_0T_E\) and \(d\ge1\),

\[
r_E\le Cd^4T_E^2.
\]

The desired result follows.

---

## 4. What exactly must Step 1 provide?

The following assumption is sufficient for the present proof.

For universal \(C_0,C_*,\varepsilon_*>0\) and a sufficiently small \(\rho>0\) fixed in advance, when \(0<T_E\le\varepsilon_*\) it must be possible to choose a common \(k_0\), \(\lambda>0\), target space rotation and orientation such that

\[
\boxed{
\lambda^2\le C_0T_E,\qquad
D_\rho+D_1+D_3\le C_*T_E.
}
\]

All the constants here must be independent of \(H,d,W,\Delta,\lambda,T_E\).

- Gradient closeness is not needed.
- \(L^\infty\) closeness is not needed.
- Control at all radii is not needed.
- Energy control outside the bubble is not used by Steps 2–4.
- The center, scale and rotation must be the same for the three radii.

\(H^1(B_4)\) closeness provides this input through the trace theorem. However, a weaker result than that is sufficient.

## 5. Is \(L^2\) closeness on the disk only sufficient?

**Yes. In fact the inequality you gave for \(R=4\) alone is sufficient.**

Suppose that

\[
\frac1\pi\int_{B_4}|\delta|^2\,dZ\le KT_E,
\qquad \lambda^2\le C_0T_E.
\]

### 5.1. Choose three suitable circles

From polar coordinates,

\[
2\int_0^4 RD_R\,dR\le KT_E.
\]

In every fixed interval \([a,b]\subset(0,4)\), for at least one \(R\),

\[
D_R\le\frac{K}{b^2-a^2}T_E.
\]

Let us choose one radius from each of the following three intervals.

\[
\begin{aligned}
R_0&\in[0.0005,0.001],\\
R_1&\in[1,1.01],\\
R_2&\in[3,3.5].
\end{aligned}
\]

For all three, \(D_{R_j}=O(T_E)\). The constants are universal.

### 5.2. Modify the bootstrap

The problem is that when \(R_1\neq1\) the standard profile is not exactly horizontal.

Let us define

\[
F=\fint_{S^1}|\tilde n(R_1X)-U(X)|^2\,d\theta.
\]

For \(h=0.01\),

\[
|n_{\rm std}(R_1X)-U(X)|^2
=\frac{2(R_1-1)^2}{1+R_1^2}.
\]

Hence

\[
F\le 2D_{R_1}+4h^2.
\]

In Step 3(iii)–(iv), replace \(D_1\) by \(F\). The target vectors of antipodal points are still \(U\) and \(-U\). The linear term is now \(\lambda R_1H_1(X)\), but since \(R_1\ge1\) the same upper bound holds.

The part of the bootstrap coefficient independent of \(T_E\) is at most

\[
66(0.002+0.000008)+164(4\cdot10^{-4})
=0.198128<\frac12.
\]

Hence for small \(T_E\), again

\[
M\le Cd^2\lambda^2W.
\]

### 5.3. Critical correction: the middle radius of Step 4

**This is where the essential mathematical danger lies in passing to the weak input.**

If we apply the original middle radius argument directly, an error \(O(Mh^2)\) appears. For fixed \(h\), this error can spoil the targeted \(O(MT_E)\) order.

The solution is to use the same \(Q\) identity, this time in the region \(t<0\).

For \(R_1\in[1,1.01]\) and on the good set,

\[
|n_3|\le0.01+0.05=0.06,
\]

hence \(t\le-1/2\).

Now

\[
Q_{11}=t-\cos^2\alpha\sin^2\psi\le t.
\]

From the Rayleigh principle,

\[
\mu_-\le Q_{11}\le-\frac12,
\qquad
\mu_+=\frac{p}{|\mu_-|}\le2p.
\]

Thus

\[
\begin{aligned}
u^TBu
&=\operatorname{Tr}(AQ)\\
&\le\Delta\mu_-+M\mu_+\\
&\le-\frac{\Delta}{2}+2M|\delta|^2.
\end{aligned}
\]

Using \(u^TBu\le M\) on the bad set,

\[
\boxed{
I(R_1\lambda)\le-\frac{\Delta}{2}+O(MT_E).
}
\]

Here the \(Mh^2\) error has disappeared completely.

At the inner and outer radii the previous positive sign argument holds unchanged. The new affine weights

\[
a=\frac{R_2^2-R_1^2}{R_2^2-R_0^2},
\qquad 1-a
\]

are positive and sum to one. As a result,

\[
\frac58\Delta
\le Cd^4W\lambda^4+CM T_E.
\]

This gives the same result (C).

**Hence there is no need to derive a circle trace inequality from the \(L^2\) control on the disk.**

---

## 6. Final referee verdict

| Claim | Verdict |
|---|---|
| Normalization and Bernstein | PASS |
| Bootstrap (i)–(v) | PASS |
| Independence of the constants | PASS |
| Radial identity and \(Q\) bounds | PASS |
| Good/bad set splitting | PASS |
| Three-radius interpolation | PASS |
| Disk \(L^2\) input only | PASS, with the modification above |
| The presented proof of Step 1 | GAP |

**(a) Is it a complete proof as written?** No.

**(b) Is it a proof modulo Step 1?** Yes.

**(c) The weakest link?** The quantitative bubble concentration in Step 1. In particular, the passage from the Laurent moments to the exterior energy bound, the controlled extension, and the compatibility of the scale of the resulting Möbius profile with the condition \(\lambda^2\le CT_E\) are not sufficiently proved in the text.

My suggestion is to reduce the target of Step 1 directly to the following two inequalities.

\[
\boxed{
\lambda^2\le CT_E,\qquad
\int_{B_4}|n(k_0+\lambda Z)-n_{\rm std}(Z)|^2\,dZ
\le CT_E.
}
\]

If these are proved, the argument on the Hamiltonian side closes.

**My confidence level:** Very high for Steps 2–4. Also very high for the sufficiency of the disk \(L^2\) input. Step 1 itself has not been verified in this assessment.
