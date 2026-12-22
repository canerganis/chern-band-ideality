# Rupflin and Woodward, Theorem 1.1, checked against estimate (1)

2026-12-15. Source: arXiv:2603.25361v1, "A sharp quantitative stability result near infinitely concentrated minimisers", M. Rupflin and S. Woodward. I read the full text through alphaXiv `get_paper_content` (a PDF extraction, so I put the sub- and superscripts back together by hand). The arXiv abstract page, checked today, lists only v1 (26 Mar 2026), math.AP with math.DG, and no journal reference.

**What I read.** All of §1, including Theorem 1.1, Remark 1.2 and the overview. "Notation and conventions". §2 up to Remark 2.1, i.e. (2.1) to (2.5). The opening of §3: the description of degree ±1 harmonic maps, Remarks 3.1 and 3.2, and the statement of Lemma 3.3. Estimate (3.8), which is stated in Theorem 3.5 and invoked again in Theorem 3.8. I saw it only in search hits. All of §5, the proof of Theorem 1.1. §7.1 up to Remark 7.1, i.e. (7.1) to (7.5).

**What I did not read.** The rest of §2 and §3 (in particular the full statements of Theorems 3.5 and 3.8), §4, §6, and §7.2 to §7.4. So below I cite the theorem and the deduction in §5. I have not checked the Lojasiewicz estimates that the deduction rests on.

## Verdict

**Yes, up to a non-explicit constant and one orientation fix.** On the flat square torus, Theorem 1.1(ii) of Rupflin and Woodward gives (1) with $C = \max(16\pi^3 C_{RW}^2,\ 64\pi C_{RW}^2)$, where $C_{RW}$ is their constant for the unit-area square torus. They do not compute $C_{RW}$. Under the standard orientations, (1) holds as written (with $m$ and $R_j \in SO(3)$) for maps of degree $-1$, which is the convention of Part I. For maps of degree $+1$, (1) holds with $m(\bar z)$ in place of $m(z)$. Read literally, with degree $+1$, $m$ and $SO(3)$, (1) is false (Lemma O below). The paper does not give Part I's explicit asymptotic constants $2\pi$ and $2$.

## (a) Statement and the definitions it uses

The formulas below are transcribed. The connecting text is mine.

1. **Energy and normalisation (§1, p. 1).** The energy is $E(v)=E(v,g_\Sigma):=\frac12\int_\Sigma|\nabla_{g_\Sigma}v|^2_{g_\Sigma}\,dv_{g_\Sigma}$ (1.1). Since $E$ is conformally invariant, the authors restrict to metrics of curvature $K\equiv1,0,-1$ for genus $\gamma=0$, $1$ and $\ge 2$. In genus 1 they also fix the area to be $1$. They consider maps of non-negative degree only.
2. **Bubble.** $\pi(x)=\big(\frac{2x}{1+|x|^2},\frac{1-|x|^2}{1+|x|^2}\big)$ and $\pi_\mu(\cdot)=\pi(\mu\,\cdot)$ (1.3). So $\pi(0)=(0,0,1)$ and $\pi(\infty)=(0,0,-1)$. By §3, $|\nabla\pi(x)|=2\sqrt2/(1+|x|^2)$.
3. **Defect.** $\delta_v:=E(v)-4\pi>0$ for every degree 1 map $v$ (1.5).
4. **Bubble metric (p. 2).** $g_{\pi,\lambda}:=\pi_\lambda^*g_{S^2}=\frac12|\nabla\pi_\lambda|^2dx^2$. Using item 2, this equals $\frac{4\lambda^2}{(1+\lambda^2|x|^2)^2}dx^2$.
5. **Charts (p. 3, Notation).** $v_a:=v\circ F_a^{-1}$, where $F_a$ are standard conformal coordinates around $a$. Such an $F_a$ is an isometry from $B_I(a)$, $I=\mathrm{inj}(\Sigma,g_\Sigma)$, onto $D_\iota=D_\iota(0)\subset(\mathbb R^2,dx^2)$, with $\iota=I$ when $\gamma=1$.
   * Remark 7.1 fixes the charts so that the transition maps are the Euclidean translations $F_{b,a}(x)=x-F_b(a)$ when $\gamma=1$.
   * The paper does not state the orientation of $F_a$ explicitly.
   * The opening of §3 says that degree $\pm1$ harmonic maps $\mathbb R^2\to S^2$ are $R\pi(\lambda J(x-x_0))$, with $R\in SO(3)$ and $J$ the identity if the degree is $1$ and a reflection if it is $-1$.
6. **Constants (Notation).** Unless the paper says otherwise, a constant $C$ is positive and depends only on $(\Sigma,g_\Sigma)$. Remark 1.2 adds that $C$ must depend on the metric, not only on the topology.

**Theorem 1.1** (p. 3). Let $(\Sigma,g_\Sigma)$ be any closed oriented surface of positive genus. Then there is $C>0$ with the following property. For every degree 1 map $v\in H^1(\Sigma,S^2)$ there exist $R\in SO(3)$, $a\in\Sigma$, $p\in S^2$ and $\lambda>1$ such that:

(i) $\|\nabla v\|_{L^2(\Sigma\setminus B_R(a),g_\Sigma)}\le CR^{-1}\delta_v^{1/2}$ for every $R\in(0,\mathrm{inj}(\Sigma,g_\Sigma))$ (1.6), and $\|v-p\|_{L^2(\Sigma,g_\Sigma)}\le C\delta_v^{1/2}(1+|\log\delta_v|)^{1/2}$ (1.7);

(ii) $\|v_a-R\pi_\lambda\|_{H^1(D_\iota,g_{\pi,\lambda})}\le C\delta_v^{1/2}$ (1.8), with $g_{\pi,\lambda}=\pi_\lambda^*g_{S^2}$, and $\lambda^{-1}\le C\delta_v^{1/2}$ (1.9).

The authors state that all the exponents are sharp; see the text around (1.10).

**The norm in (1.8).** I searched the text and found no separate definition. §5 proves (1.8) in two pieces, after reducing to $R=\mathrm{Id}$ by replacing $v$ with $R^{-1}v$:

1. (5.12): $\|v_a-\pi_\lambda\|_{L^2(D_\iota,g_{\pi,\lambda})}\le C\delta_v^{1/2}$. The paper calls this "the $L^2$ version of the $H^1$-estimate (1.8)".
2. After (5.15): $\|v_a-\pi_\lambda\|_{\dot H^1(D_\iota,g_{\pi,\lambda})}=\|\nabla(v_a-\pi_\lambda)\|_{L^2(D_\iota)}\lesssim\delta_v^{1/2}$.

So the $H^1$ norm is the weighted $L^2$ part plus the conformally invariant Dirichlet part. Below I use only the first piece, in the form $\|v_a-R\pi_\lambda\|_{L^2(D_\iota,g_{\pi,\lambda})}\le C\delta_v^{1/2}$.

**The comparison maps and the scale.**

1. The statement uses two comparison objects: the constant $p$ away from $a$ in (i), and the pure rotated bubble $R\pi_\lambda$ on the chart disc in (ii). The statement does not glue them. Remark 1.2 says the result cannot be expected with $p=R\pi(\infty)$.
2. A glued map appears only inside the proof. This is $\bar z_{\lambda,a}$ from their reference [26], (7.1) to (7.2).
   * Near $a$ it is $\hat v_{\lambda,a}=\pi_\lambda+\frac2\lambda b^j_a$, where $b^j_a$ is a correction from the regular part of Green's function.
   * It is interpolated to $H_{\lambda,a}(p)=\pi(\infty)+\frac2\lambda(\nabla_aG(p,a)-\nabla_yJ_a(0,0),0)$, which is harmonic on $\Sigma\setminus\{a\}$. Here $-\Delta_pG(p,a)=2\pi(\delta_a-\mathrm{Area}^{-1})$.
   * The result is then projected to $S^2$.
   * The proof shows $\int_\Sigma|\nabla v-\nabla\bar z|^2\le C\delta_v$ (5.13), for $R=\mathrm{Id}$, and $\|\bar z_a-\pi_\lambda\|_{C^1(D_\iota)}\lesssim\lambda^{-1}$ (5.14).
3. The scale $\lambda$ in the theorem is the scale of the harmonic limit $U_\infty=R\pi(\lambda(x-x_0))$ of their flow, (5.9) to (5.11). It satisfies $\lambda\sim\mu_0$ and $|x_0|+\lambda^{-1}\lesssim\delta_v^{1/2}$. It is not defined as the minimiser of any distance.

## (b) Derivation of (1) on $T^2=\mathbb R^2/(2\pi\mathbb Z)^2$

**Step 0: normalisation.**

1. Let $\Sigma=\mathbb R^2/\mathbb Z^2$ with $g_\Sigma=dy^2$. It is flat, has area 1, and has $I=\iota=1/2$.
2. The homothety $\Phi(k)=k/(2\pi)$ maps our torus onto $\Sigma$. It is conformal and preserves orientation.
3. For $u:T^2\to S^2$ put $v:=u\circ\Phi^{-1}$, so $v(y)=u(2\pi y)$. Dirichlet energy is conformally invariant in dimension 2, so $E(v,g_\Sigma)=E(u)$, $\deg v=\deg u$, and
$$\delta_v=E(u)-4\pi=4\pi T.$$
4. The area normalisation therefore changes nothing except the factor $2\pi$ in the scale.

**Step 1: dictionary.**

1. Since $F_a$ is an isometry of the disc $B_{1/2}(a)$ onto $D_{1/2}(0)$ and sends $a$ to $0$, it has the form $F_a(y)=Q(\hat y-\hat a)$ for some $Q\in O(2)$, where hats denote lifts.
2. Put $p:=2\pi\hat a$ and $\Lambda:=2\pi/\lambda$. Then $v_a(x)=u(p+2\pi Q^{-1}x)$.
3. Substitute $x=Qw/\lambda$. Then $v_a(Qw/\lambda)=u(p+\Lambda w)$.
4. Also $\pi_\lambda(Qw/\lambda)=\pi(Qw)=\hat Q\,\pi(w)$ with $\hat Q=\mathrm{diag}(Q,1)\in O(3)$, so the domain rotation is absorbed into the target.
5. The measure transforms as $dv_{g_{\pi,\lambda}}=\frac{4\lambda^2}{(1+\lambda^2|x|^2)^2}dx=\frac{4}{(1+|w|^2)^2}dw$.
6. **The scale here is $\lambda_j=\Lambda=2\pi/\lambda_{RW}$.**

**Step 2: weighted $L^2$ on the unit disc.**

1. Suppose $\lambda\ge1/\iota=2$. Then $D_{1/\lambda}\subset D_\iota$, and $|w|<1$ corresponds to $|x|<1/\lambda$.
2. On $|w|\le1$ the weight satisfies $4/(1+|w|^2)^2\ge1$. Writing $S:=R\hat Q\in O(3)$,
$$\int_{|w|<1}|u(p+\Lambda w)-S\pi(w)|^2dw\le\int_{D_{1/\lambda}}|v_a-R\pi_\lambda|^2dv_{g_{\pi,\lambda}}\le\|v_a-R\pi_\lambda\|^2_{L^2(D_\iota,g_{\pi,\lambda})}\le C_{RW}^2\,\delta_v=4\pi C_{RW}^2T.$$
3. The condition $\lambda\ge2$ holds whenever $C_{RW}(4\pi T)^{1/2}\le\frac12$, that is for $T\le T_0:=1/(16\pi C_{RW}^2)$, by (1.9).
4. As a bonus, the same computation gives the weighted bound on the whole bubble region $|w|<\iota\lambda$ with the spherical weight, together with the Dirichlet bound there. This is stronger than (1), which only asks for the unit disc.

**Step 3: orientation.** This step matters. Up to a rotation, $m$ is not $\pi$:
$$m(z)=\mathrm{diag}(1,1,-1)\,\pi(z)=\mathrm{diag}(1,-1,-1)\,\pi(\bar z).$$
Under the standard orientations, $J(\pi)=+\frac12|\nabla\pi|^2$, so $\deg\pi=+1$, and $J(m)=-\frac12|\nabla m|^2$, so $\deg m=-1$. For $S\in O(3)$ one has $J(S\pi)=\det S\cdot J(\pi)$.

*Lemma O.* Let $d\in\{\pm1\}$, $\deg n_j=d$, $T_j\to0$, $\lambda_j\to0$ and $S_j\in O(3)$, and suppose $\int_{D_1}|n_j(p_j+\lambda_jz)-S_j\pi(z)|^2dz\to0$. Then $\det S_j=d$ for all large $j$.

*Proof.*

1. Put $f_j(z)=n_j(p_j+\lambda_jz)$. Once $2\lambda_j<\pi$, the disc $D_2$ embeds in the torus.
2. Pointwise, $|n_x+s\,n\times n_y|^2=|\nabla n|^2-2sJ(n)$. Taking $s=d$ and integrating over the torus gives $\int|n_x+d\,n\times n_y|^2=2E-8\pi=8\pi T_j$.
3. This quantity is scale invariant, so $G_j:=\partial_1f_j+d\,f_j\times\partial_2f_j\to0$ in $L^2(D_2)$. Also $\int_{D_2}|\nabla f_j|^2\le 2E(n_j)$.
4. Pass to a subsequence with $f_j\rightharpoonup f$ in $W^{1,2}(D_2)$, strongly in $L^2$, and $S_j\to S$.
5. The product $f_j\times\partial_2f_j$ is strongly convergent in $L^2$ times weakly convergent in $L^2$, so it converges in $\mathcal D'$. Hence $\partial_1f+d\,f\times\partial_2f=0$ on $D_1$, where $f=S\pi$.
6. For the conformal map $S\pi$, pointwise $|\partial_1f+d\,f\times\partial_2f|^2=(1-d\det S)|\nabla f|^2$.
7. Since $|\nabla\pi|>0$ everywhere, this forces $\det S=d$. ∎

Consequences:

1. The orientation of the RW chart does not matter, and no threshold in $T$ is needed for it.
   * By Remark 7.1 all transition maps are translations, so every chart $F_a$ has the same linear part $Q$. This $Q$ is fixed by the surface and does not depend on $v$.
   * Degree $+1$ maps with $T\to0$ exist by (1.2). For such a sequence, RW gives $\det S_j=\det(R_j\hat Q)=\det Q$, and Lemma O forces this to equal $+1$.
   * Hence $Q\in SO(2)$, and $\det S=+1$ for every degree $+1$ map and every $T$. This agrees with the paper's convention in §3 ($J=\mathrm{Id}$ for degree 1).
2. Read literally, with $\deg n_j=+1$, the matrix $R_jm$ and $R_j\in SO(3)$, (1) fails. Indeed $R_jm=(R_j\,\mathrm{diag}(1,1,-1))\pi$ with $\det=-1\ne d$. This holds even with $o(1)$ in place of $CT_j$.

**Step 4: conclusion.**

1. *Degree $-1$, as in Part I.* Let $\sigma(k)=(k_1,-k_2)$ and $u:=n\circ\sigma$, which has degree $+1$.
   * Steps 2 and 3 give $u(p+\Lambda w)\approx S\pi(w)$ with $\det S=1$.
   * Then $n(\sigma p+\Lambda z)=u(p+\Lambda\bar z)\approx S\pi(\bar z)=S\,\mathrm{diag}(1,-1,-1)\,m(z)$.
   * Set $p_j:=\sigma p$ and $R_j:=S\,\mathrm{diag}(1,-1,-1)\in SO(3)$. The map $z\mapsto\bar z$ preserves $D_1$ and Lebesgue measure.
2. *Degree $+1$.* Directly, $n(p+\Lambda z)\approx S\,\mathrm{diag}(1,-1,-1)\,m(\bar z)$.
3. *Constants, for $T\le T_0$.*
$$\lambda_j^2=\frac{4\pi^2}{\lambda_{RW}^2}\le4\pi^2C_{RW}^2\cdot4\pi T=16\pi^3C_{RW}^2\,T,\qquad \frac1\pi\int_{|z|<1}|n_j(p_j+\lambda_jz)-R_jm(z)|^2dz\le\frac{4\pi C_{RW}^2T}{\pi}=4C_{RW}^2\,T.$$
   Also $\lambda_j\le2\pi C_{RW}(4\pi T_j)^{1/2}\to0$.
4. *For $T>T_0$* the claim is trivial: the left side is at most $4\le(4/T_0)T=64\pi C_{RW}^2T$, and any $\lambda_j^2\le T_0$ will do.

**Up to constants only.** Each step above is an exact inequality except one: $C_{RW}$ itself is not explicit. It depends on the conformal class of the torus and is produced by their compactness and Lojasiewicz arguments, which I did not read. So RW gives (1) with *some* universal $C$ for the square torus.

**Effect on Part II.** Part II, §II.4 (lines 830 to 849) uses $L\le(2\sqrt\pi+o(1))d\sqrt{T_E}$ and $\eta\le(\sqrt2+o(1))\sqrt{T_E}$. If RW is used in place of Part I, these become $L\le C'd\sqrt{T_E}$ and $\eta\le C'\sqrt{T_E}$. Formula (23) is a sum of terms of order $d^4T_E^2$ when $d\ge1$. So, as II.4 is written, one would still get $\liminf T_E/\sqrt{r_E}\ge c/d^2$, but with $c$ not explicit instead of $10^{-5}$. I did not check Part II itself.

## (c) Hypotheses of RW that our setting might not meet

1. **Positive genus, closed and oriented.** Met.
2. **Flat metric of area 1.** Our torus has area $4\pi^2$. This is handled exactly by the homothety in Step 0. The only places it enters are $\lambda_j=2\pi/\lambda_{RW}$ and the requirement $\lambda_{RW}\ge1/\iota=2$.
3. **$v\in H^1$ of degree exactly $1$.** Smooth maps qualify. The sign has to match the orientation; maps of degree $-1$ go through the reflection $\sigma$, which is an isometry of the square torus. See Step 3.
4. **$C=C(\Sigma,g_\Sigma)$.** This is fine for one fixed square torus. It is not uniform over tori, and Remark 1.2 says it must blow up under degeneration in moduli space. A different Brillouin zone shape, for example a hexagonal lattice, is a different conformal class and gets its own constant.
5. **Status.** arXiv v1, no journal reference as of today. The proof relies on Theorem 3.8 (§6 and §7, not read by me), on their reference [26] for $\bar z$, on [21], on Topping [31] and on Struwe [30].
6. **Irrelevant for (1).** The outer constant $p$ may differ from $R\pi(\infty)$ (Remark 1.2). (1) does not see this, because it only looks at $|z|<1$ in bubble coordinates.

## (d) Independent read of Part I (lines 19 to 405)

**Checked and correct.**

1. (2): $\int|F|^2=2E+8\pi\deg=8\pi T$ for degree $-1$.
2. The linearisation $F(m+w)=D_mw-w\times w_y$.
3. $m\cdot w=-|w|^2/2$.
4. (7), by the second variation: $\int|F(m_t)|^2=2(E(m_t)-E(m))$ at fixed degree, and $|\nabla m|^2dz=2\,dA$.
5. The spectrum $\ell(\ell+1)$ of the ambient Dirichlet form on tangent fields ($\nabla^*\nabla+1$ is the Hodge Laplacian on the unit sphere).
6. The $\ell=1$ space equals the six BP variations. I checked $D_m(e\times m)=0$ via the Jacobi identity. Translations and dilation complete the conformal Killing fields.
7. The arithmetic of (8).
8. $Db=0$ for $b\leftrightarrow2/\bar z$.
9. The flux integral: the integrand on a small circle is $2e_1/r$, so $\int_QDf=-4\pi a\,e_1$. With (9) by Cauchy-Schwarz, $16\pi^2a^2\le4\pi^2\cdot8\pi\tau$.
10. The expansion (11).
11. (12), including $\int_{\partial Q}\partial_\nu m_j=-\int_Q|\nabla m_j|^2m_j=O(\lambda_j^2)$, because $\int_{S^2}y\,dA=0$.
12. The contradiction $0=\frac12$ when $\tau=0$.
13. The final assembly with $dA\ge dz$ on $|z|\le1$.

**Gaps.** None is fatal. All are standard steps that are asserted rather than proved.

1. **I.1 compactness is a sketch.** Several steps are only stated: trace convergence on almost every circle (a subsequence chosen per circle), the gluing cylinder, $F(n_*)=0$ via the distributional limit of $n_j\times\partial_yn_j$, and the bubble carrying all the energy. The text also does not write out the derivation of (3), the global $\dot H^1(Q)$ convergence, from energy accounting (no neck, constant body map).
2. **The domain $Q$ is fixed before centring.** $E(m_j;Q)=4\pi+O(\lambda_j^2)$, (12) and the flux step all need $Q$ to be a fundamental square centred at $p_j$, or at least with $\mathrm{dist}(p_j,\partial Q)$ bounded below. The text only centres the coordinates in I.4.
3. **The interior minimum in I.2 needs a non-degeneracy that is not proved.** One needs a uniform lower bound on the $\dot H^1(Q)$ distance between BP maps whose parameters differ by a fixed rescaled amount. The text calls this "local independence" and does not prove it.
4. **(5) on truncated annuli.** The dyadic annuli meet the boundary of the rescaled square, so the Poincaré constants there need a remark. Only the case $V=0$ of (5) is used later.
5. **(7) for $V\in W^{1,2}$.** (7) is derived for smooth $V$. Extending it to $V\in W^{1,2}(S^2)$ needs density; both sides are continuous because $\int|\nabla m|^2|V|^2=2\int_{S^2}|V|^2$. This is not written.
6. **The constants are not effective.** $\varepsilon_j^2=O(T_j)$ and the $o(1)$ in $2\pi+o(1)$ and $2+o(1)$ come from contradiction along subsequences. So (1) in Part I is sequential. A uniform version ("for $T\le T_0(\epsilon)$") follows by contradiction, but $T_0$ is not computable. In this sense Part I's constants are explicit only asymptotically, and RW's are not explicit at all.

**Agreement between the two sources.** Part I and RW give the same rates: $\lambda^2\lesssim T$, and weighted $L^2\lesssim T$ on the bubble. RW also gives the $\dot H^1$ bound and the outer estimates.

**My reading, not checked further.** Part I's flux step and RW's Green's function correction in (7.2) seem to handle the same obstruction. The dipole $2\lambda x/|x|^2$ cannot be periodised holomorphically on a torus, because $-\Delta G=2\pi(\delta_a-\mathrm{Area}^{-1})$. Cauchy-Schwarz in I.4 would be an equality when $Df$ is constant, i.e. for the periodic, non-holomorphic, Weierstrass-zeta-type correction. This suggests the constant $2\pi$ in $a^2\le2\pi\tau$ may be the natural one there.
