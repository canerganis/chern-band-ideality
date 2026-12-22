CONJECTURE SURVIVES

Not only do all adversarial constructions fail, Conjecture (C) can be proved quantitatively: there is a universal constant $c > 0$ such that every range-$d$ real symmetric $3\times 3$ model on $T^2$ with simple orientable bottom band of degree $1$ satisfies $T_E \ge \frac{c}{d^2} \sqrt{r_E}$.

---

### Task 1: Adversarial attempts to break Conjecture (C)

Every attempt below is tested under the normalization $W = 1$, fixed hopping range $d$, and $T_E \ll 1$.

1. **Bubbles not at a near-triple degeneracy.**
   Fails. Because $T_E \ll 1$, the map $n: T^2 \to S^2$ concentrates as a stereographic bubble of radius $\lambda$ around some $k_0 \in T^2$ with $\lambda^2 \lesssim T_E$. In $B_{2\lambda}(k_0)$, $n$ visits an orthonormal frame $e_1, e_2, e_3$ (up to $O(\sqrt{T_E})$). Letting $k_j \in B_{2\lambda}(k_0)$ be points with $|n(k_j) - e_j| \le C\sqrt{T_E}$ and using the Bernstein Lipschitz bound $\|\nabla H\|_\infty \le C d W$,
   $$e_j^T H(k_0) e_j \le \lambda_1(k_j) + C T_E M + 4 C d \lambda W \le \lambda_1(k_0) + C T_E M + 8 C d \lambda W,$$
   where $M = \max_{B_{4\lambda}(k_0)}(\lambda_3 - \lambda_1)$. Summing over $j = 1, 2, 3$ gives $\mathrm{Tr}(H(k_0) - \lambda_1(k_0) I) = (\lambda_2 - \lambda_1) + (\lambda_3 - \lambda_1) \le 3 C T_E M + 24 C d \lambda W$, so $M \le O(d \lambda W)$. Averaging over the antipodal equator circle $|k - k_0| = \lambda$ (see Task 2) tightens this to $M \le O(d^2 \lambda^2 W)$ on $B_{4\lambda}(k_0)$. A bubble of radius $\lambda$ cannot sit away from a near-triple degeneracy.

2. **Bubbles with diverging blow-up coefficients (large first or second derivatives).**
   Split into linear and quadratic terms around $k_0$ (after shifting $H_{33}(k) \equiv 0$ so $H(k_0 + k) = H_0 + H_1(k) + H_2(k) + \dots$):
   (a) *Large first derivatives ($\|H_1\| \gg d^2 \lambda W$):* Fails. On $|X| = 1$, the stereographic profile satisfies $n_{\mathrm{std}}(-X) = -n_{\mathrm{std}}(X)$, so $n_{\mathrm{std}}(X)^T H_1(X) n_{\mathrm{std}}(X)$ is odd in $X$. Summing the Rayleigh inequality at $k_0 \pm \lambda X$ cancels $H_1$ on the left and leaves $\lambda(\mu_{\min}(H_1(X)) + \mu_{\min}(-H_1(X))) = -\lambda(\mu_{\max}(H_1(X)) - \mu_{\min}(H_1(X))) \le -\lambda \|H_1(X)\|_{\mathrm{op}}$ on the right (since $e_3^T H_1 e_3 = 0$ forces $\mu_{\min} \le 0 \le \mu_{\max}$). Averaging over $X \in S^1$ forces $\|H_1\| \le O(d^2 \lambda W)$ (full bootstrap in Task 2).
   (b) *Large second derivatives ($\|H_2\| \sim d^2 W$, so $\lambda^2 \|H_2\| / \Delta \to \infty$):* This **does** occur in genuine range-$2$ models, for example
   $$H(k) = w_0(k) w_0(k)^T - h(k) h(k)^T,$$
   with $w_0(k) = (-\sin k_y, \sin k_x, 0)^T$ and $h(k) = (\lambda \sin k_x, \lambda \sin k_y, \cos k_x + \cos k_y - 2 + \lambda^2/2)^T$. Here $w_0(k) \cdot h(k) \equiv 0$ identically on $T^2$, so $n = h/|h|$ is exact, $\Delta = \frac{1}{4}\lambda^4$, and $\lambda_3(\lambda X) = \lambda^2 |X|^2 + O(\lambda^4)$, giving a blow-up coefficient $\lambda_3 / \Delta \sim \lambda^{-2} \to \infty$. However, this still only achieves $r_E \sim \lambda^4$ and $T_E \sim \lambda^2 \sim \sqrt{r_E}$: as shown in Task 2, the unique quadratic PSD mode compatible with $n_{\mathrm{std}}$ is $c r^2 e_\theta e_\theta^T$, which is orthogonal to the radial vector $e_r$ and leaves the radial bound $\Delta \lesssim d^4 W \lambda^4$ intact.

3. **Several bubbles or merons.**
   Fails at the map level. Multiple integer bubbles with $\sum m_i = 1$ and at least two nonzero $m_i$ satisfy $\sum |m_i| \ge 3$, so $\frac{1}{2}\int |\nabla n|^2 \ge 12\pi$ and $T_E \ge 2$. Splitting degree $1$ into two merons of radius $\lambda$ separated by distance $L \gg \lambda$ forces $n$ to wind once around the equator on the annulus $\lambda \ll r \ll L$ around each meron, costing $T_E \ge \frac{1}{4}\ln(L/\lambda) \to \infty$.

4. **Using the freedom $\lambda_2 \neq \lambda_3$ (Schur complement / cubic-quadratic coupling).**
   Fails. Test the full $SO(2)$-equivariant family in the moving orthonormal frame $(e_\theta, e_r, e_3)$ (where $r^2 e_\theta e_\theta^T$, $r^2 e_r e_r^T$, and $r^2 (e_\theta e_r^T + e_r e_\theta^T)$ are all degree-$2$ matrix polynomials in $(x, y)$, and $r e_\theta, r e_r, r^3 e_\theta, r^3 e_r$ are degree $1$ and $3$):
   $$H(r) = \begin{pmatrix} c_0 + a r^2 + a_4 r^4 & \gamma r^2 + \gamma_4 r^4 & \alpha_1 r + \alpha_3 r^3 \\ \gamma r^2 + \gamma_4 r^4 & c_0 + b r^2 + b_4 r^4 & \beta_1 r + \beta_3 r^3 \\ \alpha_1 r + \alpha_3 r^3 & \beta_1 r + \beta_3 r^3 & 0 \end{pmatrix}.$$
   Two subcases illustrate the exact mechanism:
   (a) *Decoupled $e_\theta$ ($\alpha_j = \gamma_j = 0$, $a = 1$):* In the $(e_r, e_3)$ block $M_{r3} = \begin{pmatrix} f(r) & g(r) \\ g(r) & 0 \end{pmatrix}$ with $f(r) = c_0 + b r^2 + b_4 r^4$ and $g(r) = \beta_3 r(r^2 - \lambda^2)$, setting $c_0 = \lambda^3$, $b = -2\lambda$, $b_4 = 1$, $\beta_3 = 1$ achieves $\Delta = \min_r \sqrt{f^2 + 4g^2} \sim \lambda^3 \gg \lambda^4$ with $O(1)$ coefficients. However, $f(r) < 0$ persists up to $r_2 \approx \sqrt{2\lambda} \gg \lambda$. Across the entire annulus $\lambda \ll r \ll \sqrt{\lambda}$, $|f(r)| \sim \lambda r^2 \ll r^3 \sim g(r)$, pinning the polar angle to $\theta(r) \approx 3\pi/4$ instead of $\pi$ and producing $T_E \gtrsim \frac{1}{8} \int_{2\lambda}^{\sqrt{\lambda}/2} \frac{1/2}{r} dr \sim \ln(1/\lambda) \to \infty$. Forcing $f$ back to positive at $r = O(\lambda)$ requires $b_4 \lambda^4 \gtrsim \beta_3 \lambda^3$, so $\beta_3 \lesssim \lambda$ and $\Delta \lesssim \lambda^4$.
   (b) *Coupled $e_\theta$ via Schur complement ($\alpha_3 \neq 0$, $a_4 = 1$, $b_4 = 0$):* Eliminating $e_\theta$ generates a positive effective quartic shift $F(r) = \frac{\alpha_3^2 r^6}{c_0 + a r^2}$ that could pull $e_3$ below $e_r$ at $r = 2\lambda$ with size $F(2\lambda) \sim \frac{\alpha_3^2}{a} \lambda^4$. To beat $\lambda^4$ requires $\eta := \frac{\alpha_3^2}{a} \gg 1$. Yet at $r = \sqrt{a}$ (where $a r^2$ meets $a_4 r^4$), the mixing angle is $\epsilon(r) = \frac{\alpha_3 r^3}{a r^2 + r^4} = \sqrt{\eta} \frac{u}{1 + u^2}$ ($u = r/\sqrt{a}$). By 2D scale invariance of Dirichlet energy, this exterior bump costs $T_E \gtrsim \eta$. Thus $\Delta \lesssim \eta \lambda^4$ while $T_E \gtrsim \lambda^2 + \eta$, which always gives $\Delta / T_E^2 \lesssim \frac{\eta \lambda^4}{(\lambda^2 + \eta)^2} \le \frac{1}{4}\lambda^2 \ll 1$ (worse than the $\lambda^4$ bound).
   In general (see Task 2), splitting $\lambda_3 > \lambda_2$ actually has the *good* sign in the exact radial identity $e_r^T B e_r = [(\lambda_2 - \lambda_1) b_2^2 + (\lambda_3 - \lambda_1) b_3^2] \cos(2\alpha)$.

5. **Non-constant outside: degenerate top part at infinity or long neck.**
   Both fail:
   (a) *Degenerate top part at infinity:* The degree-2 no-wrapping lemma (Fact 3) does **not** actually require a strict gap at infinity. Suppose $P(x, y)$ has degree $\le 2$ (shifted so $P_{33} \equiv 0$) with simple bottom eigenvalue on $\mathbb{R}^2$ and $n(r e) \to -e_3$ as $r \to \infty$ for all $e \in S^1$. Continuity of the eigenvector equation $r^{-2} P(r e) n(r e) = r^{-2} \lambda_1(r e) n(r e)$ still forces $P_2(e) e_3 = 0$ (so $v = (P_{13}, P_{23})$ is affine) and $B_2(e) \succeq 0$ (positive semidefinite). Since $v \not\equiv 0$ (otherwise $P$ is block diagonal and $\lambda_1$ cannot remain simple while $n$ moves from $+e_3$ to $-e_3$), pick $e$ with $L e \neq 0$ where $v(p_0 + p) = L p$. Along $p_0 + t e$, $u_+ = \pm u_- =: u \perp L e$, and $q(t) = u^T B(p_0 + t e) u$ has leading coefficient $u^T B_2(e) u \ge 0$, so $q$ is convex. Convexity alone contradicts $q(t_\pm) < 0 < q(0)$ for $t_- < 0 < t_+$.
   (b) *Long neck:* Write any radial profile in stereographic coordinates as $w(z) = \lambda(r) / z$. Then $\partial_{\bar z} w = \frac{1}{2} \lambda'(r) / r$, and the exact ideality deficit is
   $$T_E = \frac{1}{\pi} \int_{T^2} \frac{|\partial_{\bar z} w|^2}{(1 + |w|^2)^2} d^2k = 2 \int_0^\rho \frac{r^3 |\lambda'(r)|^2}{(r^2 + \lambda(r)^2)^2} dr.$$
   To transition from $\lambda(\lambda_0) = \lambda_0$ (the equator) to $\lambda(\rho) = 0$ over $[\lambda_0, \rho]$ with $r \gg \lambda(r)$, Cauchy-Schwarz gives $T_E \gtrsim \frac{\lambda_0^2}{\rho^2}$, which is minimized at $\rho = O(1)$ with $T_E \ge \frac{\lambda_0^2}{4\pi}(1 - o(1))$. Stretching the transition into a long neck cannot reduce $T_E$ below $c \lambda_0^2$.

---

### Task 2: Weakest point of the heuristic in Fact 4, and how to close it

**The weakest point.**
Fact 4 assumes that if $\lambda^4 d^4 W \ll \Delta$, then the rescaled degree-3 Taylor polynomial $P_\lambda(X) = (T_3(k_0 + \lambda X) - T_{3,33} I) / \Delta$ controls $n$ on the bubble and converges to a finite degree-3 polynomial (with scalar cubic part) to which Fact 3 applies. This breaks in two ways:
1. *Unbounded blow-up coefficients and non-strict limit gap:* As demonstrated by $H = w_0 w_0^T - h h^T$ in Task 1.2(b), the normalized blow-up $H(k_0 + \lambda X)/\Delta$ **can** have diverging quadratic coefficients of size $\lambda^2 / \Delta \to \infty$ while wrapping with $T_E \sim \lambda^2$. Rescaling by the largest coefficient produces the limit profile
   $$Q_\infty(X, Y) = c \begin{pmatrix} Y^2 & -XY & 0 \\ -XY & X^2 & 0 \\ 0 & 0 & 0 \end{pmatrix},$$
   whose bottom eigenvalue is identically degenerate ($\lambda_1 = \lambda_2 = 0$ everywhere on $\mathbb{R}^2$), violating Fact 3's simplicity hypothesis.
2. *Finite-disk cubic term:* On a finite ball $|X| \le R$, $H_3(X)$ need not be scalar as long as $H_4$ catches up at a larger scale $R \gg 1$ (if $\lambda^4 \ll \Delta \ll \lambda^3$, the cubic term $\frac{\lambda^3}{\Delta} H_3(X)$ can also diverge).

Notably, one can classify *all* nonzero positive semidefinite polynomial matrices $\tilde{Q}(X, Y)$ of degree $\le 3$ that annihilate $N(X, Y) = (2X, 2Y, 1 - X^2 - Y^2)^T$:
1. Since $\tilde{Q} \succeq 0$ everywhere on $\mathbb{R}^2$, its top degree must be even, so $\deg \tilde{Q} \le 2$.
2. Evaluating at $(0, 0)$ ($N = e_3$) and at $\infty$ ($R^{-2} N \to -e_3$) forces $\tilde{Q}_{33}$ to be purely linear; being $\ge 0$ on $\mathbb{R}^2$, $\tilde{Q}_{33} \equiv 0$, so the entire third row and column vanish by positive semidefiniteness.
3. The upper-left $2\times 2$ block $B(X, Y) \succeq 0$ satisfies $B(X, Y)(X, Y)^T \equiv 0$, forcing $B(X, Y) = c \begin{pmatrix} Y^2 & -XY \\ -XY & X^2 \end{pmatrix}$ with $c \ge 0$.

Thus $Q_\infty$ above is the **unique** degenerate limit profile of degree $\le 3$.

**Closing the gap (complete proof of Conjecture (C)).**
Instead of blowing up $H/\Delta$ and using compactness, project onto the radial direction $u(\theta)$ orthogonal to $w_0 = r e_\theta$ and average over $\theta$. This simultaneously eliminates the diverging $e_\theta e_\theta^T$ mode and all odd Taylor terms ($H_1$ and $H_3$).

Assume $T_E \le \varepsilon_0$ (for $T_E > \varepsilon_0$, $T_E \ge \varepsilon_0 \sqrt{r_E}$ holds trivially since $r_E \le 1$).

1. *Quantitative bubble stability on $T^2$.* For $T_E \le \varepsilon_0 \ll 1$, $n$ concentrates at a single centre $k_0 \in T^2$ with bubble scale $\lambda$ satisfying $\lambda^2 \le C_0 T_E$. Outside $B_{1/2}(k_0)$, Stokes' theorem on Laurent moments of the stereographic coordinate $w$ gives $E_{T^2 \setminus B_{1/2}}(n) \le C T_E$. Extending harmonically across $\partial B_\rho(k_0)$ yields a degree-1 map $\hat{n}: S^2 \to S^2$ with energy deficit $\le C' T_E$. By sharp $H^1$ stability of degree-1 harmonic maps on $S^2$ (coercivity of the second variation modulo conformal Killing fields), after an $SO(3)$ rotation of $\mathbb{R}^3$ and choice of orientation $\sigma \in \{\pm 1\}$, the rescaled map $\tilde{n}(Z) = n(k_0 + \lambda Z)$ and $\delta(Z) := \tilde{n}(Z) - n_{\mathrm{std}}(Z)$ satisfy
   $$\int_{|Z| \le 4} \left(|\nabla \delta|^2 + |\delta|^2\right) d^2Z \le C_1 T_E,$$
   where $n_{\mathrm{std}}(R e_\theta) = \sin\alpha_{\mathrm{std}}(R) (u(\theta), 0) + \cos\alpha_{\mathrm{std}}(R) e_3$, $u(\theta) = (\cos(\sigma\theta), \sin(\sigma\theta))$, $\sin\alpha_{\mathrm{std}}(R) = \frac{2R}{1+R^2}$, $\cos\alpha_{\mathrm{std}}(R) = \frac{1-R^2}{1+R^2}$. By the 2D trace inequality, for any fixed $R \in (0, 4)$,
   $$\frac{1}{2\pi} \int_0^{2\pi} |\delta(R e_\theta)|^2 d\theta \le C(R) T_E.$$

2. *Normalization and Bernstein bounds.* Shift $H$ by a constant so $\|H(k)\|_{\mathrm{op}} \le W/2$, then replace $H(k)$ by $H(k) - H_{33}(k) I$. Now $H_{33}(k) \equiv 0$, $\|H_{ij}\|_\infty \le W$, harmonics stay in $|R_x|, |R_y| \le d$, and Bernstein's inequality gives $\|\nabla^m H\|_{\mathrm{op}} \le C_m d^m W$. Write $H = \begin{pmatrix} B & v \\ v^T & 0 \end{pmatrix}$ and expand around $k_0$: $H(k_0 + k) = H_0 + H_1(k) + H_2(k) + H_3(k) + O(d^4 W |k|^4)$.

3. *Bootstrap bound $M := \max_{B_{4\lambda}(k_0)} (\lambda_3 - \lambda_1) \le C d^2 \lambda^2 W$.*
   Fix a small universal radius $R_0 \in (0, 1/10)$ to be chosen below.
   (i) On $\partial B_{R_0}$, $\|n_{\mathrm{std}}(R_0 e_\theta) - e_3\| \le 2 R_0$. Since $(H - \lambda_1 I) n = 0$ and $H_{33} \equiv 0$, the first two components of $(H - \lambda_1 I) e_3$ equal $v$, giving $\|v(k)\| \le M \|e_3 - n(k)\| \le M(2 R_0 + |\delta|)$. Averaging over $\theta \in [0, 2\pi)$ kills $v_1(e_\theta)$ and gives $\|v_0\| \le M(2 R_0 + \sqrt{C(R_0) T_E}) + O(d^2 \lambda^2 W)$.
   (ii) Likewise, $0 = e_3^T H e_3 = \lambda_1 + (e_3 - (e_3 \cdot n) n)^T (H - \lambda_1 I) (e_3 - (e_3 \cdot n) n) \le \lambda_1 + M \|e_3 - n\|^2$, so for any fixed unit $e \in \mathbb{R}^2$, $e^T B(k) e \ge \lambda_1(k) \ge -M(8 R_0^2 + 2|\delta|^2)$. Averaging on $\partial B_{R_0}$ gives $\mu_{\min}(B_0) \ge -M(8 R_0^2 + 2 C(R_0) T_E) - O(d^2 \lambda^2 W)$.
   (iii) On $\partial B_1$, $n_{\mathrm{std}}(e_\theta) = (u(\theta), 0)$, so $u(\theta)^T B(k_0 + \lambda e_\theta) u(\theta) \le \lambda_1 + M |\delta|^2 \le M |\delta|^2$ (as $\lambda_1 \le e_3^T H e_3 = 0$). Averaging over $\theta$ gives $\frac{1}{2}\mathrm{Tr}(B_0) \le C(1) T_E M + O(d^2 \lambda^2 W)$. Combining with (ii) yields $\|B_0\| \le M(8 R_0^2 + C'(R_0) T_E) + O(d^2 \lambda^2 W)$, hence $\|H_0\| \le M(3 R_0 + C''(R_0)\sqrt{T_E}) + O(d^2 \lambda^2 W)$.
   (iv) On $|X| = 1$, $n_{\mathrm{std}}(-X) = -n_{\mathrm{std}}(X)$, so summing $u(\theta)^T H(k_0 \pm \lambda X) u(\theta) \le \lambda_1(k_0 \pm \lambda X) + M|\delta(\pm X)|^2$ and using $\lambda_1(k_0 \pm \lambda X) \le \lambda \mu_{\min}(\pm H_1(X)) + \|H_0\| + O(d^2 \lambda^2 W)$ yields
   $$\lambda \|H_1(X)\|_{\mathrm{op}} \le \lambda (\mu_{\max}(H_1(X)) - \mu_{\min}(H_1(X))) \le 4\|H_0\| + M(|\delta(X)|^2 + |\delta(-X)|^2) + O(d^2 \lambda^2 W).$$
   Averaging over $X \in S^1$ gives $\lambda \|H_1\| \le C_a \|H_0\| + C_b T_E M + O(d^2 \lambda^2 W)$.
   (v) Since $M \le 2\|H_0\| + 8\lambda \|H_1\| + O(d^2 \lambda^2 W)$, substituting (iv) and (iii) yields $M \le [(2 + 8 C_a)(3 R_0 + C''(R_0)\sqrt{T_E}) + 8 C_b T_E] M + O(d^2 \lambda^2 W)$. Choosing $R_0$ small enough so $(2 + 8 C_a) 3 R_0 \le 1/4$, and then $\varepsilon_0$ small enough so the remaining factor is $\le 1/4$, we obtain $M \le C d^2 \lambda^2 W$.

4. *Exact radial identity and 3-radius argument.* Define
   $$I(r) := \frac{1}{2\pi} \int_0^{2\pi} u(\theta)^T B(k_0 + r e_\theta) u(\theta) \, d\theta.$$
   Because $u(\theta + \pi) = -u(\theta)$, both the linear ($r^1$) and cubic ($r^3$) Taylor terms are odd in $e_\theta$ and integrate to $0$, leaving
   $$I(r) = c_0 + c_2 r^2 + O(d^4 W r^4).$$
   Now at any point $k$, write the true bottom eigenvector as $n = (\sin\alpha \, \hat w, \cos\alpha)$ and decompose $u(\theta) = \cos\psi \, \hat w + \sin\psi \, \hat w_\perp$. Let $A := H - \lambda_1 I$ restricted to $n^\perp = \mathrm{span}(e_\alpha, (\hat w_\perp, 0))$, where $e_\alpha = (\cos\alpha \, \hat w, -\sin\alpha)$ and $\Delta I_2 \preceq A \preceq M I_2$. Since $e_3 = \cos\alpha \, n - \sin\alpha \, e_\alpha$ satisfies $0 = e_3^T H e_3 = \lambda_1 + \sin^2\alpha \, e_\alpha^T A e_\alpha$, eliminating $\lambda_1$ gives the exact identity
   $$u(\theta)^T B u(\theta) = \mathrm{Tr}(A Q), \qquad Q = \begin{pmatrix} \cos^2\psi \cos^2\alpha - \sin^2\alpha & \cos\psi \sin\psi \cos\alpha \\ \cos\psi \sin\psi \cos\alpha & \sin^2\psi \end{pmatrix}.$$
   The $2\times 2$ matrix $Q$ has $\mathrm{Tr}(Q) = \cos(2\alpha) + \sin^2\psi \sin^2\alpha$ and $\det(Q) = -\sin^2\alpha \sin^2\psi \le 0$. When $\cos(2\alpha) > 0$, its eigenvalues satisfy $\mu_+(Q) \ge \cos(2\alpha)$ and $\mu_-(Q) \ge \det(Q)/\mathrm{Tr}(Q) \ge -\frac{\sin^2\alpha \sin^2\psi}{\cos(2\alpha)}$, so
   $$u(\theta)^T B u(\theta) \ge \Delta \cos(2\alpha) - M \frac{\sin^2\alpha \sin^2\psi}{\cos(2\alpha)}.$$
   Notice that when $\psi = 0$, the negative term vanishes identically regardless of $M$: the diverging $e_\theta e_\theta^T$ direction is completely killed.
   Evaluate $I(r)$ at the three radii $r_0 = R_0 \lambda$, $r_1 = \lambda$, and $r_2 = 3\lambda$:
   (i) At $r_0 = R_0 \lambda$ and $r_2 = 3\lambda$: on the good set $\{|\delta| \le 1/20\}$, we have $|\cos\alpha| \ge 3/4$, hence $\cos(2\alpha) \ge 1/8$ and $\sin^2\alpha \sin^2\psi \le |\delta|^2$, giving $u^T B u \ge \frac{1}{8}\Delta - 8 M |\delta|^2$. On the bad set $\{|\delta| > 1/20\}$ (of normalized measure $\le 400 C(R) T_E$ by Chebyshev), $u^T B u \ge \lambda_1 \ge -M$. Thus
   $$I(R_0 \lambda) \ge \frac{1}{8}(1 - O(T_E))\Delta - O(M T_E), \qquad I(3\lambda) \ge \frac{1}{8}(1 - O(T_E))\Delta - O(M T_E).$$
   (ii) At $r_1 = \lambda$: $e_3 \cdot n = \delta_3$, so $0 = e_3^T H e_3 \ge \lambda_1 + \Delta(1 - \delta_3^2)$, giving $u^T B u \le \lambda_1 + M |\delta|^2 \le -\Delta(1 - |\delta|^2) + M |\delta|^2$, and therefore
   $$I(\lambda) \le -(1 - O(T_E))\Delta + O(M T_E).$$
   Finally, since $q(r) = c_0 + c_2 r^2$ is affine in $r^2$, $q(\lambda) = \frac{8}{9 - R_0^2} q(R_0 \lambda) + \frac{1 - R_0^2}{9 - R_0^2} q(3\lambda)$. Substituting the three bounds yields
   $$\frac{9}{8}(1 - O(T_E))\Delta \le C d^4 W \lambda^4 + O(M T_E) \le C_1 d^4 W \lambda^4 + C_2 d^2 W \lambda^2 T_E.$$
   Using $\lambda^2 \le C_0 T_E$ gives $r_E = \Delta / W \le C' d^4 T_E^2$, hence $T_E \ge \frac{c}{d^2} \sqrt{r_E}$.

---

### Task 3: Middle band question

**Excluded for degrees 1, 2, and 3; achievable at degree 4.** More generally, if the middle eigenvector $n_2$ of a real symmetric $3\times 3$ polynomial matrix $P(x, y)$ of degree $m$ (with $\lambda_1 < \lambda_2 < \lambda_3$ everywhere on $\mathbb{R}^2$ and $n_2(x, y) \to n_\infty$ uniformly as $|(x, y)| \to \infty$) has wrapping degree $D \in \mathbb{Z}$, then necessarily $m \ge 4 |D|$. For $|D| = 1$, this excludes degrees $1, 2, 3$.

**Proof of exclusion ($m \ge 4 |D|$).**
Rotate $\mathbb{R}^3$ so $n_\infty = -e_3$. Because $\lambda_1 < \lambda_2 < \lambda_3$ everywhere on the contractible plane $\mathbb{R}^2$, there exist smooth unit eigenvectors $n_1, n_2, n_3: \mathbb{R}^2 \to S^2$ forming a right-handed orthonormal frame everywhere.

1. *Winding number of $n_3$ at infinity.* Since $n_2$ extends continuously to $S^2 = \mathbb{R}^2 \cup \{\infty\}$ with degree $D$ and $n_2(\infty) = -e_3$, the pullback tangent bundle $n_2^*(TS^2)$ has Euler number $e(n_2^*(TS^2)) = D \cdot e(TS^2) = 2D$. On the disk $D_R$ ($R \gg 1$), $n_3$ is a global section of $n_2^\perp$; near $\infty$, $n_2 \approx -e_3$ so $n_3(R e_\theta)$ projects to a nowhere-vanishing vector in the horizontal plane $\mathbb{R}^2 \times \{0\}$. By the clutching formula for the Euler number, the winding number of this horizontal projection $\hat w_3(\theta) = (\cos\phi(\theta), \sin\phi(\theta))$ around $\partial D_R$ is $\pm 2D$.

2. *Constructive addition in the traceless $2\times 2$ block.* Write $n_j = (w_j, z_j)$ with $w_j \in \mathbb{R}^2$ and $z_j \in \mathbb{R}$, and let $B(x, y)$ be the upper-left $2\times 2$ block of $P(x, y)$. Since $w_1 w_1^T + w_2 w_2^T + w_3 w_3^T = I_2$,
   $$B - \lambda_2 I_2 = (\lambda_3 - \lambda_2) w_3 w_3^T - (\lambda_2 - \lambda_1) w_1 w_1^T.$$
   Take the traceless part $\mathring{M} = M - \frac{1}{2}(\mathrm{Tr}\, M) I_2$:
   $$\mathring{B} = (\lambda_3 - \lambda_2) \mathring{(w_3 w_3^T)} - (\lambda_2 - \lambda_1) \mathring{(w_1 w_1^T)}.$$
   Let $\epsilon(R) := \max_\theta \|n_2(R e_\theta) - (-e_3)\| \to 0$ as $R \to \infty$. Then $z_1^2 + z_3^2 = 1 - z_2^2 \le 2\epsilon(R)$, so $\|w_1\|, \|w_3\| = 1 + O(\epsilon(R))$ and $|w_1 \cdot w_3| = |z_1 z_3| = O(\epsilon(R))$. Thus $\hat w_1 = \pm \hat w_3^\perp + O(\epsilon(R))$, which implies $-\mathring{(w_1 w_1^T)} = +\mathring{(\hat w_3 \hat w_3^T)} + O(\epsilon(R))$. Because both $\lambda_3 - \lambda_2 > 0$ and $\lambda_2 - \lambda_1 > 0$ are strictly positive, the two terms **add constructively**:
   $$\frac{\mathring{B}(R e_\theta)}{\lambda_3(R e_\theta) - \lambda_1(R e_\theta)} = \frac{1}{2} \begin{pmatrix} \cos 2\phi(\theta) & \sin 2\phi(\theta) \\ \sin 2\phi(\theta) & -\cos 2\phi(\theta) \end{pmatrix} + O(\epsilon(R))$$
   uniformly in $\theta$. Defining the complex polynomial $F(x, y) := \frac{1}{2}(B_{11}(x, y) - B_{22}(x, y)) + i B_{12}(x, y)$ of total degree $\le m$, for sufficiently large $R$ the function $F(R e_\theta)$ never vanishes on $S^1$ and is homotopic in $\mathbb{C} \setminus \{0\}$ to $e^{2 i \phi(\theta)}$. Therefore
   $$\mathrm{wind}(F(R e_\theta)) = 2 \, \mathrm{wind}(\hat w_3) = \pm 4D.$$

3. *Polynomial degree bound.* Setting $z = e^{i\theta}$, $x = \frac{R}{2}(z + z^{-1})$, $y = \frac{R}{2i}(z - z^{-1})$, the function $G(z) := z^m F(R\cos\theta, R\sin\theta)$ is a complex polynomial in $z$ of degree at most $2m$ with no zeros on $|z| = 1$. By the argument principle, $\mathrm{wind}(G|_{|z|=1}) \in \{0, 1, \dots, 2m\}$, so $|\mathrm{wind}(F(R e_\theta))| = |\mathrm{wind}(G|_{|z|=1}) - m| \le m$. Hence $m \ge 4|D|$. Notice this holds without any assumption on the gap growth at infinity.

**Explicit degree-4 construction for $|D| = 1$.**
Take the unnormalized stereographic frame vectors (mutually orthogonal, with $\|A\| = \|B\| = \|N\| = 1 + r^2$ where $r^2 = x^2 + y^2$):
$$A(x, y) = \begin{pmatrix} 1 - x^2 + y^2 \\ -2xy \\ -2x \end{pmatrix}, \qquad B(x, y) = \begin{pmatrix} -2xy \\ 1 + x^2 - y^2 \\ -2y \end{pmatrix}, \qquad N(x, y) = \begin{pmatrix} 2x \\ 2y \\ 1 - r^2 \end{pmatrix}.$$
Then
$$P(x, y) := B(x, y) B(x, y)^T - A(x, y) A(x, y)^T$$
is a real symmetric $3\times 3$ polynomial matrix of degree $4$ whose eigenvalues are $\lambda_1 = -(1+r^2)^2 < \lambda_2 = 0 < \lambda_3 = +(1+r^2)^2$ everywhere on $\mathbb{R}^2$, with middle eigenvector $n_2(x, y) = N(x, y)/(1+r^2)$ tending uniformly to $-e_3$ at infinity and wrapping $S^2$ once.
