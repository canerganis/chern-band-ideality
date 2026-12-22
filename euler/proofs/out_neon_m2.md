PROVED

We prove a slightly stronger statement: under (b) and mere simplicity $\lambda_2(x, y) > \lambda_1(x, y)$ everywhere on $\mathbb{R}^2$ (even without a uniform lower bound on the gap), the continuous lift $n : \mathbb{R}^2 \cup \{\infty\} \to S^2$ with $n(\infty) = +e_3$ never takes the value $-e_3$. Consequently $n$ is null-homotopic and has degree $d = 0$.

### 1. Block reduction and consequences of (b)

Write $P(x, y)$ in $(2+1) \times (2+1)$ block form:
$$P(x, y) = \begin{pmatrix} A(x, y) & v(x, y) \\ v(x, y)^T & c(x, y) \end{pmatrix},$$
where $A(x, y) \in \operatorname{Sym}_2(\mathbb{R})$, $v(x, y) \in \mathbb{R}^2$, and $c(x, y) \in \mathbb{R}$ have polynomial entries of total degree at most $2$. Define
$$Q(x, y) := P(x, y) - c(x, y) I_3 = \begin{pmatrix} B(x, y) & v(x, y) \\ v(x, y)^T & 0 \end{pmatrix}, \qquad B(x, y) := A(x, y) - c(x, y) I_2.$$
Subtracting $c(x, y) I_3$ shifts all eigenvalues by $-c(x, y)$ without changing eigenvectors or eigenvalue gaps. Thus $Q(x, y)$ has eigenvalues $\mu_1(x, y) < \mu_2(x, y) \le \mu_3(x, y)$ with $\mu_2 - \mu_1 = \lambda_2 - \lambda_1 \ge 1$ everywhere, and $n(x, y)$ is the unit bottom eigenvector of $Q(x, y)$.

Decompose $B = B_0 + B_1 + B_2$, $v = v_0 + v_1 + v_2$, and $c = c_0 + c_1 + c_2$ into homogeneous parts of degree $0, 1, 2$ in $(x, y)$. For every unit vector $e = (\cos\theta, \sin\theta)^T \in S^1$, condition (b) states that $e_3$ is an eigenvector of $P_2(e)$ whose eigenvalue is strictly below the other two eigenvalues of $P_2(e)$. Since
$$P_2(e) e_3 = \begin{pmatrix} v_2(e) \\ c_2(e) \end{pmatrix},$$
this forces $v_2(e) = 0$ for all $e \in S^1$, and hence $v_2 \equiv 0$ on $\mathbb{R}^2$ by homogeneity. Therefore $v(x, y) = v_0 + v_1(x, y)$ is affine. Moreover,
$$Q_2(e) = P_2(e) - c_2(e) I_3 = \begin{pmatrix} B_2(e) & 0 \\ 0 & 0 \end{pmatrix}$$
has eigenvalue $0$ (for $e_3$) strictly below the two eigenvalues of $B_2(e)$. Hence $B_2(e)$ is strictly positive definite ($B_2(e) \succ 0$) for every $e \in S^1$.

### 2. Proof that $-e_3$ is not in the image of $n$

Suppose for contradiction that $n(p_0) = -e_3$ for some $p_0 \in \mathbb{R}^2$. Then $Q(p_0) e_3 = \mu_1(p_0) e_3$, which reads
$$\begin{pmatrix} v(p_0) \\ 0 \end{pmatrix} = \begin{pmatrix} 0 \\ \mu_1(p_0) \end{pmatrix}.$$
Thus $v(p_0) = 0$ and $\mu_1(p_0) = 0$. At $p_0$, the matrix $Q(p_0) = \operatorname{diag}(B(p_0), 0)$ has eigenvalues $0$ and the two eigenvalues of $B(p_0)$. Since $\mu_1(p_0) = 0$ is strictly smaller than $\mu_2(p_0)$, both eigenvalues of $B(p_0)$ are strictly positive (in fact at least $1$), so $B(p_0) \succ 0$.

Because $v = v_0 + v_1$ is affine and $v(p_0) = 0$, we have
$$v(p_0 + t e) = v(p_0) + t v_1(e) = t v_1(e) \qquad \text{for all } t \in \mathbb{R},\ e \in \mathbb{R}^2.$$
We consider two cases according to the linear part $v_1$.

**Case 1: $v_1 \equiv 0$.**
Then $v \equiv 0$ everywhere on $\mathbb{R}^2$, so $Q(x, y) = \operatorname{diag}(B(x, y), 0)$ for all $(x, y) \in \mathbb{R}^2$. Writing $n(x, y) = (\xi, z)^T$ with $\xi \in \mathbb{R}^2$ and $z \in \mathbb{R}$, the eigenvector equation $Q n = \mu_1 n$ yields $B\xi = \mu_1 \xi$ and $0 = \mu_1 z$. If both $\xi \neq 0$ and $z \neq 0$, then $\mu_1 = 0$ and both $(\xi, 0)^T$ and $e_3$ are linearly independent eigenvectors of $Q(x, y)$ with eigenvalue $0$, contradicting simplicity of $\mu_1(x, y)$. Therefore at every $(x, y) \in \mathbb{R}^2$, either $\xi = 0$ (so $z = \pm 1$) or $z = 0$. The continuous function $n_3(x, y) = e_3^T n(x, y)$ on connected $\mathbb{R}^2$ thus takes values only in $\{-1, 0, +1\}$, so it is constant. This contradicts $n_3(p_0) = -1$ and $\lim_{|(x, y)| \to \infty} n_3(x, y) = +1$.

**Case 2: $v_1 \not\equiv 0$.**
Choose a unit vector $e \in S^1$ such that $w := v_1(e) \neq 0$, and let $u \in \mathbb{R}^2$ be a unit vector orthogonal to $w$ (explicitly, $u = (-w_2, w_1)^T / |w|$). Restrict $n$ to the line $t \mapsto p_0 + t e$ and set $g(t) := e_3^T n(p_0 + t e)$. Then $g$ is continuous on $\mathbb{R}$, $g(0) = e_3^T (-e_3) = -1 < 0$, and since $|p_0 + t e| \to \infty$ as $t \to \pm\infty$,
$$\lim_{t \to +\infty} g(t) = +1 \qquad \text{and} \qquad \lim_{t \to -\infty} g(t) = +1.$$
By the Intermediate Value Theorem, there exist $t_+ > 0$ and $t_- < 0$ such that $g(t_+) = g(t_-) = 0$.

Fix $t \in \{t_+, t_-\}$. Since $g(t) = 0$, we can write $n(p_0 + t e) = (\xi, 0)^T$ with $\xi \in \mathbb{R}^2$ and $|\xi| = 1$. The eigenvector equation $Q(p_0 + t e) n(p_0 + t e) = \mu_1(p_0 + t e) n(p_0 + t e)$ gives
$$\begin{pmatrix} B(p_0 + t e) \xi \\ t w^T \xi \end{pmatrix} = \begin{pmatrix} \mu_1(p_0 + t e) \xi \\ 0 \end{pmatrix}.$$
From the third component, $t (w^T \xi) = 0$. Since $t \neq 0$, we obtain $w^T \xi = 0$. Because $w \neq 0$ in $\mathbb{R}^2$, its orthogonal complement in $\mathbb{R}^2$ is $1$-dimensional and spanned by $u$; since $|\xi| = |u| = 1$, we must have $\xi = \pm u$.

Evaluating the Rayleigh quotient of $Q(p_0 + t e)$ at $n(p_0 + t e)$ gives
$$u^T B(p_0 + t e) u = \xi^T B(p_0 + t e) \xi = n(p_0 + t e)^T Q(p_0 + t e) n(p_0 + t e) = \mu_1(p_0 + t e).$$
On the other hand, $e_3$ is a unit vector orthogonal to the bottom eigenvector $n(p_0 + t e)$ of the real symmetric matrix $Q(p_0 + t e)$. Expanding $e_3$ in an orthonormal eigenbasis $\{n(p_0 + t e), y_2, y_3\}$ of $Q(p_0 + t e)$ with eigenvalues $\mu_1 < \mu_2 \le \mu_3$ yields
$$0 = e_3^T Q(p_0 + t e) e_3 \ge \mu_2(p_0 + t e) > \mu_1(p_0 + t e).$$
Define the polynomial $q(t) := u^T B(p_0 + t e) u$. Then we have shown
$$q(t_+) < 0 \qquad \text{and} \qquad q(t_-) < 0.$$

However, because every entry of $B(x, y) = B_0 + B_1(x, y) + B_2(x, y)$ has total degree at most $2$, expanding $B(p_0 + t e)$ in powers of $t$ gives a quadratic polynomial whose constant term is $B(p_0)$ and whose $t^2$ coefficient is $B_2(e)$. Thus
$$q(t) = \alpha + \beta t + \gamma t^2,$$
with
$$\alpha = q(0) = u^T B(p_0) u > 0 \qquad (\text{since } B(p_0) \succ 0)$$
and
$$\gamma = u^T B_2(e) u > 0 \qquad (\text{since } B_2(e) \succ 0).$$
Set $\lambda := \frac{-t_-}{t_+ - t_-}$ and $1 - \lambda = \frac{t_+}{t_+ - t_-}$. Since $t_- < 0 < t_+$, we have $\lambda > 0$, $1 - \lambda > 0$, and $\lambda t_+ + (1 - \lambda) t_- = 0$. Therefore
$$\lambda q(t_+) + (1 - \lambda) q(t_-) = \alpha + \gamma \big(\lambda t_+^2 + (1 - \lambda) t_-^2\big) = \alpha + \gamma (-t_+ t_-) > 0,$$
because $\alpha > 0$, $\gamma > 0$, and $-t_+ t_- > 0$. This contradicts $\lambda q(t_+) + (1 - \lambda) q(t_-) < 0$.

Hence no $p_0 \in \mathbb{R}^2$ satisfies $n(p_0) = -e_3$.

### 3. Degree computation

Since $n(p) \neq -e_3$ for all $p \in \mathbb{R}^2$ and $n(\infty) = +e_3 \neq -e_3$, the continuous map $n : S^2 \to S^2$ omits $-e_3$, so $n(x) \cdot e_3 > -1$ for all $x \in S^2$. Define $H : S^2 \times [0, 1] \to S^2$ by
$$H(x, s) := \frac{(1 - s) n(x) + s e_3}{|(1 - s) n(x) + s e_3|}.$$
The squared norm of the numerator is
$$|(1 - s) n(x) + s e_3|^2 = (1 - 2s)^2 + 2s(1 - s)\big(1 + n(x) \cdot e_3\big) > 0$$
for all $x \in S^2$ and $s \in [0, 1]$, since $(1 - 2s)^2$ and $2s(1 - s)(1 + n(x) \cdot e_3)$ are nonnegative and cannot vanish simultaneously. Thus $H$ is a continuous homotopy from $H(\cdot, 0) = n$ to the constant map $H(\cdot, 1) \equiv e_3$. By homotopy invariance of Brouwer degree, $d = \deg(n) = 0$.

### Remark on the partial facts

This directly explains the 1D versus 2D behavior you observed. Along a single ray $t \in [0, \infty)$ starting at $p_0$, a convex quadratic $q(t)$ with $q(0) > 0$ and $\gamma > 0$ can dip negative at some $t_+ > 0$, allowing the bottom eigenvector to flip from $-e_3$ at $t = 0$ to $+e_3$ at $t = +\infty$. Extending the same line to $t < 0$, however, forces $q(t) > 0$ for all $t < 0$, so $n_3$ can never vanish on the negative ray; therefore $n(-\infty) = -e_3$ disagrees with $n(+\infty) = +e_3$, obstructing any gapped 2D extension. Consequently, for real $3\times 3$ polynomial profiles constant at infinity, the minimal degree for a nonzero degree $d$ is indeed $4$.
