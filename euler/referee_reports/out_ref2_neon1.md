NO FATAL ERROR

### Line-by-line findings

1. **Section 2.4, line 3 ("The pullback of the area form of $S^2$ is $dA=\frac{4\,dz}{(1+|z|^2)^2}$")** [MINOR]
   Since $\deg m = -1$, the pullback of the oriented area 2-form $\omega_{S^2}$ is $m^*\omega_{S^2} = J(m)\,dz = -\frac{4\,dz}{(1+|z|^2)^2} = -dA$, not $+dA$. What is defined is the pullback of the unsigned area measure $|m^*\omega_{S^2}|$.

2. **Section 3.1, Theorem M statement, line 1 ("points $p_j$, scales $\lambda_j\to 0$")** [MINOR]
   Positivity $\lambda_j > 0$ (and $p_j \in \mathbb T^2$ or $\mathbb R^2$) is omitted from the statement of Theorem M, whereas Corollary M' explicitly claims $\lambda > 0$. State $\lambda_j > 0$ explicitly.

3. **Section 3.2, Lemma 3.1 statement, line 1 ("translating $k$ and rotating the target by a constant element of $SO(3)$")** [MINOR]
   The phrasing conflates the $j$-dependent translation $k \mapsto k + c_j$ used in the proof ("translate so that $c_j=0$") with the $j$-independent rotation $O^T \in SO(3)$. State explicitly that each $n_j$ is translated by a $j$-dependent shift $c_j \in \mathbb T^2$.

4. **Section 3.2, Lemma 3.1 proof, *Dictionary*, paragraph 2 ("With the possible reflection $\sigma$ ... this gives: $\tilde n_j(\kappa) := n_j(c_j + \lambda_j \kappa) \to Om$")** [FIXABLE]
   If the reflection $\sigma(k) = (k_x, -k_y)$ is applied so that Proposition 5 is invoked on $P_j \circ \sigma$ with output centres $c_j'$, then $(n_j \circ \sigma)(c_j' + \lambda_j \kappa) = n_j(\sigma(c_j') + \lambda_j \sigma(\kappa))$. Rewriting this as $n_j(c_j + \lambda_j \kappa)$ requires setting $c_j := \sigma(c_j')$ and substituting $\kappa \mapsto \sigma(\kappa)$, not keeping the unreflected centre $c_j'$. (Also, in the same paragraph, $4\int_{D_\rho}\operatorname{tr}g$ switches notation from $B_\rho$ to $D_\rho$.)
   *Repair:* In the reflected case, set $c_j = \sigma(c_j')$ before substituting $\kappa \mapsto \sigma(\kappa)$. (Note also that since $\Phi(\kappa)=[\hat a+\bar\kappa\hat b]$ has Bloch degree $-1$, the reflected branch would force $\det O = -1$, which is then ruled out by the *Orientation* step.)

5. **Section 3.2, Lemma 3.1 proof, *Orientation*, line 1 ("$\int_{B_\rho}|F(\tilde n_j)|^2\le 8\pi T_j\to 0$ by (3.1) and scale invariance")** [MINOR]
   For a fixed $\rho > 0$, the inequality $\int_{B_\rho}|F(\tilde n_j)|^2 \le \int_{\mathbb T^2}|F(n_j)|^2 = 8\pi T_j$ holds only once $j$ is large enough that $\rho\lambda_j \le \pi$, so that $c_j + \lambda_j B_\rho$ embeds injectively into $\mathbb T^2$. Add the condition $\rho\lambda_j \le \pi$ for large $j$.

6. **Section 3.3, Lemma 3.2(iii) statement, line 2 ("Let $K$ be a closed ball around $g_0$")** [MINOR]
   Specify finite positive radius so that $K$ is compact (needed for existence of minimisers $g_j \in K$ and for $c_\varepsilon > 0$ on $K \setminus B_\varepsilon(g_0)$).

7. **Section 3.3, "After Step 2", item 3, last line ("$\int_Q \nabla(n_j-m_j)\cdot\nabla\psi_\alpha(\tfrac{\cdot-p_j}{\lambda_j})\,d^2k=0$")** [MINOR]
   $\nabla\psi_\alpha(\frac{\cdot-p_j}{\lambda_j})$ is ambiguous between $\nabla_k\big(\psi_\alpha(\frac{k-p_j}{\lambda_j})\big)$ and $(\nabla\psi_\alpha)(\frac{k-p_j}{\lambda_j})$. The two differ by the positive scalar $\lambda_j$, so the vanishing equation is unaffected, but the bracket should be explicit.

8. **Section 3.4, Lemma 3.3(a), statement and proof** [MINOR]
   First, $v_j$ is defined on $Q_j$, so $B_\rho \subset Q_j$ holds only for $j$ large enough that $\rho \le \rho_j$; the statement should be $\sup_{j \ge j_0(\rho)}\|v_j\|_{L^2(B_\rho)} < \infty$ (or $\limsup_j$). Second, in the contradiction step ("then $v_j/|\beta_j|\to b$ in $L^2(B_1)$ with $b$ a constant unit vector"), one must pass to a further subsequence so that the unit vectors $\beta_j/|\beta_j| \in S^2$ converge to $b$.

9. **Section 3.4, Lemma 3.3(c), proof, lines 4 to 6 ("$Z_j$ contains the annulus $B_{\rho_j}\setminus B_{\rho_j/2}$, which overlaps $A_{k_j}\cup A_{k_j+1}$ up to a bounded number of dyadic steps, so $|\fint_{Z_j}v_j|\le C(1+k_j)\le C(1+|\log\lambda_j|)$")** [FIXABLE]
   Three errors occur here:
   (i) By definition of $k_j$, $2^{k_j+2} > \rho_j$, so $A_{k_j+1} = \{2^{k_j+1}\le |z| < 2^{k_j+2}\}$ is not contained in $B_{\rho_j}$ and in general leaves $Q_j$ (for example, when $\rho_j$ is close to $2^{k_j+1}$, $2^{k_j+2}$ exceeds the outer radius $\sqrt 2\pi/\lambda_j$ of $Q_j$). Thus $v_j$ is not even defined on $A_{k_j+1}$, and the dyadic bound was only established for $0 \le k \le k_j$.
   (ii) If $A_{k_j+1}$ is dropped, the overlap $A_{k_j} \cap (B_{\rho_j}\setminus B_{\rho_j/2}) = \{\rho_j/2 \le |z| < 2^{k_j+1}\}$ can have arbitrarily small relative area as $\rho_j \uparrow 2^{k_j+2}$, so comparing averages via this overlap does not produce a uniform constant $C$.
   (iii) After bounding $|\fint_{Z_j} v_j|$, the proof omits the step applying Poincaré on $Z_j$ to control the mean square deviation $\fint_{Z_j}|v_j - \fint_{Z_j} v_j|^2$ and deduce the stated bound on $\fint_{Z_j}|v_j|^2$.
   *Repair:* Introduce the intermediate annulus $U_j := B_{\rho_j}\setminus B_{2^{k_j}} \subset B_{\rho_j} \subset Q_j$. Since $2^{k_j+1} \le \rho_j < 2^{k_j+2}$, the outer-to-inner radius ratio $\rho_j / 2^{k_j}$ lies in $[2, 4)$, so $U_j$ has a uniformly bounded scale-invariant Poincaré constant. Both $A_{k_j}$ and $R_j := B_{\rho_j}\setminus B_{\rho_j/2}$ lie in $U_j$ with uniformly positive area ratios ($|A_{k_j}|/|U_j| \ge 1/5$ and $|R_j|/|U_j| \ge 3/4$), and $R_j \subset Z_j$ with $|R_j|/|Z_j| \to \frac{3\pi/4}{4-\pi/4} > 0$. Poincaré on $U_j$ bounds $|\fint_{R_j}v_j - \fint_{A_{k_j}}v_j| \le C\|\nabla v_j\|_{L^2(U_j)} \le C$, and Poincaré on $Z_j$ bounds both $|\fint_{Z_j}v_j - \fint_{R_j}v_j| \le C\|\nabla v_j\|_{L^2(Z_j)} \le C$ and $\fint_{Z_j}|v_j - \fint_{Z_j}v_j|^2 \le C\|\nabla v_j\|_{L^2(Z_j)}^2 \le C$. Combining these with $|\fint_{A_{k_j}}v_j| \le C(1+k_j)$ yields $\fint_{Z_j}|v_j|^2 \le C'(1+k_j)^2 \le C''(1+|\log\lambda_j|)^2$.

10. **Section 3.4, Lemma 3.3(c), proof, line 4 ("a connected Lipschitz domain whose shape converges to $Q\setminus B_{\pi/2}$, so its scale invariant Poincaré constant is bounded")** [MINOR]
    Domain convergence alone does not guarantee uniform Poincaré constants without a uniform bilipschitz equivalence. State explicitly that since $p_j \to 0$, there are smooth diffeomorphisms from $Q\setminus B_{\pi/2}$ onto $(Q-p_j)\setminus B_{(\pi-|p_j|)/2}$ (matching $x \mapsto x - p_j$ near $\partial Q$ and $x \mapsto \frac{\pi-|p_j|}{\pi}x$ on $B_{\pi/2}$) with bilipschitz constants $1 + O(|p_j|) \to 1$.

11. **Section 3.4, Lemma 3.3(d), proof, last two lines ("Since $B_{2^{k_j+1}}\cup Z_j = Q_j$, letting $K\to\infty$ gives (d)")** [MINOR]
    To pass to the limit in $K$, one also needs $\int_{\mathbb R^2\setminus B_{2^K}} |\nabla m|^2 |V|^2 \to 0$, i.e. finiteness $\int_{\mathbb R^2}|\nabla m|^2|V|^2 < \infty$. Add the one-line justification: for every $K$, $\int_{B_{2^K}}|\nabla m|^2|V|^2 = \lim_j \int_{B_{2^K}}|\nabla m|^2|v_j|^2 \le \sup_j \int_{Q_j}|\nabla m|^2|v_j|^2 < \infty$, hence $\int_{\mathbb R^2}|\nabla m|^2|V|^2 < \infty$ by monotone convergence.

12. **Section 3.4, Lemma 3.4, proof, line 3 ("On $B_\rho$:")** [MINOR]
    As in Lemma 3.3(a), this requires $j$ sufficiently large that $B_\rho \subset Q_j$.

13. **Section 3.4, Lemma 3.5, proof, lines 1 to 6** [MINOR]
    Three compressed steps should be made explicit:
    (i) Writing "$m_t = (m+tV)/|m+tV|$, a smooth map $S^2\to S^2$ of degree $-1$" conflates the compactified domain $\mathbb R^2\cup\{\infty\} \cong S^2$ (on which $m_t = \tilde m_t \circ m$ has degree $-1$) with the target $S^2$ (on which $V$ is defined and $\tilde m_t(y) = (y+tV(y))/|y+tV(y)|$ has degree $+1$).
    (ii) To justify integrating the $O(t^3)$ pointwise remainders in $|F(m_t)|^2$ and $|\nabla m_t|^2$ over the unbounded domain $\mathbb R^2$, note explicitly that every derivative of the remainder $R(t, m(z))$ satisfies $|\nabla_z(R(t, m(z)))| \le C|\nabla_z m(z)| \in L^2(\mathbb R^2)$ uniformly for small $|t|$ because $R \in C^\infty([-t_0, t_0]\times S^2)$.
    (iii) In "$\int \nabla m\cdot \nabla V = \int |\nabla m|^2 m\cdot V = 0$", integrating by parts on $\mathbb R^2$ omits verification that the boundary term on $\partial B_R$ vanishes as $R\to\infty$ ($|\partial_r m|\,|V|\cdot 2\pi R = O(R^{-1}) \to 0$; or equivalently, transfer the integral to the closed manifold $S^2$ by conformal invariance).

14. **Section 3.4, Cited fact (S)** [MINOR]
    All stated identities are mathematically valid (assuming $\{Y_{\ell q}\}_q$ is an orthogonal basis of spherical harmonics of degree $\ell$), but $\nabla V$ here switches meaning from the Euclidean gradient on $\mathbb R^2$ (used in Lemma 3.5) to the Levi-Civita covariant derivative on $S^2$. Also, as marked by the author, it is cited without proof.

---

### Verdicts

1. **Section 2.4 identities**: PROVED
2. **Lemma 2.2**: PROVED
3. **Theorem M**: NOT PROVED (only stated in this part; proof spans Sections 3.2 to 3.7 and rests on cited Proposition 5 of `qgeo/proof_rigidity.md`)
4. **Corollary M'**: PROVED MODULO Theorem M (and the cited fact $T_E(n) > 0$, with $\lambda_j > 0$ made explicit in Theorem M)
5. **Lemma 3.1**: PROVED MODULO Proposition 5 of `qgeo/proof_rigidity.md` (with the centre fix $c_j = \sigma(c_j')$ in the reflected branch)
6. **Lemma 3.2**: PROVED
7. **Lemma 3.3**: NOT PROVED (fixable error in the proof of (c) on $Z_j$; parts (a), (b), (e) are PROVED, and (d) is PROVED MODULO (c))
8. **Lemma 3.4**: PROVED
9. **Lemma 3.5**: PROVED
10. **Cited fact (S)**: NOT PROVED (classical fact cited without proof; statements are mathematically correct)
