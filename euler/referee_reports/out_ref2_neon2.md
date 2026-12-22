NO FATAL ERROR

## Line by line findings

1. **Lemma 3.6, lines 4 to 6** ("which is the ambient Dirichlet product on $S^2$. For a smooth eigenfield $\psi$ with eigenvalue $2$ this product equals $2\langle V,\psi\rangle_{L^2}$, so $V$ is $L^2$ orthogonal to the $\ell=1$ space and $\int|\nabla^{amb}V|^2\ge6\int|V|^2$"):
   **What is wrong:** The proof conflates the ambient componentwise Laplacian $-\Delta_{S^2}$ on $\mathbb{R}^3$-valued maps with the tangential operator $A = P_{TS^2}(-\Delta_{S^2}) = -\Delta^{TS^2} + 1$ on $TS^2$. While the three rotational modes $\omega \times p$ satisfy $-\Delta_{S^2}\psi = 2\psi$ ambiently, the three conformal translation/dilation modes $\nabla_{S^2}p_i = e_i - p_i p$ do not: ambiently they split into $\ell = 0$ and $\ell = 2$ spherical harmonics and satisfy $-\Delta_{S^2}(e_i - p_i p) = 2(e_i - p_i p) - 4p_i p$. Therefore $\int_{S^2} \nabla^{amb} V \cdot \nabla^{amb}\psi_\alpha \, dA = 2\langle V, \psi_\alpha \rangle_{L^2}$ fails unless one explicitly uses the tangency condition $V \cdot p = 0$ a.e. to kill the normal component $-4p_i p$. Likewise, the spectral gap $\int|\nabla^{amb}V|^2 \ge 6\int|V|^2$ is for $P_{TS^2}(-\Delta_{S^2})$ on $W^{1,2}(S^2; TS^2)$ (whose eigenvalues are $\ell(\ell+1)$ for $\ell \ge 1$), not for the ambient Laplacian on $\mathbb{R}^3$-valued maps (which has eigenvalue $0$ at $\ell = 0$). Finally, the proof does not record that the six modes $\psi_\alpha$ from Step 2 span the full 6-dimensional $\ell = 1$ eigenspace of $P_{TS^2}(-\Delta_{S^2})$ (specifically, $\partial_x m = (e_1 - p_1 p) - e_2 \times p$, $\partial_y m = (e_2 - p_2 p) + e_1 \times p$, $z\cdot\nabla m = e_3 - p_3 p$, together with $e_i \times p$).
   **Classification:** FIXABLE.
   **Repair:** State that on $W^{1,2}(S^2; TS^2)$ the quadratic form $\int_{S^2}|\nabla^{amb}V|^2 dA$ is associated with the tangential operator $P_{TS^2}(-\Delta_{S^2}) = -\Delta^{TS^2} + 1$ (whose spectrum by Hodge decomposition is $\{\ell(\ell+1) : \ell \ge 1\}$), note that the six $\psi_\alpha$ span its $\ell=1$ eigenspace with $P_{TS^2}(-\Delta_{S^2}\psi_\alpha) = 2\psi_\alpha$, and invoke $V \cdot p = 0$ a.e. in $\int_{S^2}\nabla^{amb}V \cdot \nabla^{amb}\psi_\alpha\, dA = \int_{S^2} V \cdot (-\Delta_{S^2}\psi_\alpha)\, dA = \int_{S^2} V \cdot P_{TS^2}(-\Delta_{S^2}\psi_\alpha)\, dA = 2\langle V, \psi_\alpha \rangle_{L^2}$.

2. **Lemma 3.7, *Bound on $Df$*, lines 12 to 13** ("$w_j\times\partial_2f_j\to0$ in $L^1$ by (3.4). Hence $F(n_j)/\varepsilon_j\rightharpoonup Df$ in $L^2(K)$"):
   **What is wrong:** Convergence of three summands weakly/strongly in $L^2(K)$ plus convergence of the fourth summand $w_j \times \partial_2 f_j \to 0$ only in $L^1(K)$ does not imply weak convergence in $L^2(K)$ without an a priori $L^2(K)$ bound on the sum. The uniform bound $\int_K |F(n_j)/\varepsilon_j|^2 \le 8\pi T_j/\varepsilon_j^2 \to 8\pi\tau < \infty$ is cited only after weak $L^2(K)$ convergence has already been claimed.
   **Classification:** FIXABLE.
   **Repair:** State $\sup_j \|F(n_j)/\varepsilon_j\|_{L^2(K)}^2 \le \sup_j 8\pi T_j/\varepsilon_j^2 < \infty$ first; then weak-$L^2(K)$ precompactness plus convergence to $Df$ in $L^1(K)$-weak (or $\mathcal{D}'(K)$) identifies the unique weak-$L^2(K)$ limit as $Df$.

3. **Lemma 3.8, lines 4 to 5** ("by the divergence theorem on $B_\rho\setminus Q$, $\rho\to\infty$, $\int_{\partial Q}\partial_\nu m_j=\int_{\mathbb R^2\setminus Q}|\nabla m_j|^2m_j=O(\lambda_j^2)$"):
   **What is wrong:** The divergence theorem on $B_\rho \setminus Q$ gives $\int_{\partial Q}\partial_\nu m_j\,ds = \int_{\partial B_\rho}\partial_r m_j\,ds + \int_{B_\rho\setminus Q}|\nabla m_j|^2 m_j$, so passing to $\rho \to \infty$ requires justifying that the outer boundary term vanishes (true because $|\partial_r m_j| = O(\lambda_j/\rho^2)$ on $\partial B_\rho$, hence $\int_{\partial B_\rho} |\partial_r m_j|\,ds = O(\lambda_j/\rho) \to 0$).
   **Classification:** MINOR.

4. **Lemma 3.8, lines 8 to 9** ("the middle term tends to $\int_{S^2}|V|^2=0$ by Lemma 3.3(d), and the boundary term is $O(a+a^2)=0$"):
   **What is wrong:** Two imprecisions: (a) the middle term in (3.5) carries a minus sign and tends to $-\int_{S^2}|V|^2 dA = 0$ (using $|\nabla m|^2 dz = 2 dA$ to cancel the factor $\frac{1}{2}$); (b) writing "$O(a+a^2)=0$" conflates the sequence $\lambda_j/\varepsilon_j$ with its limit $a=0$ (the divided boundary term is $O(\lambda_j/\varepsilon_j + \lambda_j^2/\varepsilon_j^2) \to 0$).
   **Classification:** MINOR.

5. **Section 3.7 (Assembly), lines 5 to 6** ("If $\tau=\infty$: ... $(\varepsilon_j^2/T_j)\frac1\pi\|v_j\|^2_{L^2(B_\rho)}\to0$ by Lemma 3.3(a)"):
   **What is wrong:** Table 3.8 records Lemma 3.3(a) as $\|v_j\|_{L^2(B_1)} = O(1)$, whereas Section 3.7 applies it to $\|v_j\|_{L^2(B_\rho)}$ for every fixed $\rho > 0$. If Lemma 3.3(a) only states the bound on $B_1$, the step to general $\rho$ is unstated.
   **Classification:** FIXABLE (conditional on the wording of Lemma 3.3(a)).
   **Repair:** Either state Lemma 3.3(a) on every fixed $B_\rho$, or note here that since $B_\rho \subset Q_j$ for large $j$ and $\|\nabla v_j\|_{L^2(Q_j)} \le 1$, Poincaré's inequality on $B_\rho$ (controlling the mean on $B_1$) upgrades $\|v_j\|_{L^2(B_1)} = O(1)$ to $\|v_j\|_{L^2(B_\rho)} = O_\rho(1)$.

6. **Section 3.7 (Assembly), last line** ("Here $\tilde n_j$ is $n_j(p_j+\lambda_j\cdot)$ after all target rotations; collecting them into $R_j\in SO(3)$ gives Theorem M"):
   **What is wrong:** Omits absorbing the initial torus-centering translation from Lemma 3.1 ($c_j = 0$ in Table 3.8) back into the final centre $p_j$.
   **Classification:** MINOR.

7. **Section 3.9, Matching item 4** ("$\rho_Q=(3.2-\frac18)\cdot\frac78=2.69$"):
   **What is wrong:** Exact product is $3.075 \cdot 0.875 = 2.690625$, not $2.69$. Because $2.69 < 2.690625$, the inclusion $B_{2.69} \subset D_{3.2\lambda_\pi}(c^*)$ still holds.
   **Classification:** MINOR.

8. **Section 3.9, Verdict, lines 2 to 3** ("uniformly for $T\le\delta_Q$, with $C_0$ not explicit; with Theorem S the asymptotic constants are explicit and give $c\approx10^{-14}/d^2$ in Theorem A"):
   **What is wrong:** Two errors in the same sentence. (a) Notation collision and false claim: six lines earlier, $C_0$ was defined as Theorem Q's $L^2$ constant $C_0 = 2.4 \cdot 10^{18}$, which IS explicit; what is not explicit in Theorem R plus Q is $c_2$ (hence the scale constant $\frac{64}{49 c_2}$, which Table 3.11 and Section 4.6 later denote by $C_0$) and $\delta_Q$. (b) Spurious $1/d^2$ factor: in Theorem A (Section 4.6), $c_A$ is the constant in $\liminf d_j^2 T_j / \sqrt{r_j} \ge c_A$ (and Section 4.6 gives $c \approx 10^{-14}$ with no $1/d^2$). Writing $c \approx 10^{-14}/d^2$ contradicts the definition of $c$ in Theorem A and Section 4.6.
   **Classification:** FIXABLE.
   **Repair:** Rename Theorem Q's constant (e.g., $C_Q = 2.4 \cdot 10^{18}$), state that $c_2$ and $\delta_Q$ (not $C_Q$) are non-explicit, and replace `$c\approx10^{-14}/d^2$` with `$c\approx10^{-14}$`.

9. **Section 4.2, Lemma 4.1 line 1 and Lemma 4.2 line 1** ("Normalise $\|R(P)\|_2=1$" and "Normalise $\|S(P)\|_2=1$"):
   **What is wrong:** The normalization assumes $\|R(P)\|_2 \neq 0$ (resp. $\|S(P)\|_2 \neq 0$) without noting the zero case (where $G \equiv 0, K \equiv 0$, resp. $G \equiv 0$, so the same explicit inversion formulas immediately give $\mathcal U(P) = 0$, resp. $P(0) = 0$).
   **Classification:** MINOR.

10. **Section 4.6, lines 2 to 5** ("Theorem M gives a further subsequence... $L_j^2=2d_j^2\lambda_j^2\le(4\pi+o(1))d_j^2T_j\to0$ and $\eta_j\to0$, so by (4.2) and $d_j\ge1$"):
    **What is wrong:** The bound $d_j \ge 1$ is invoked only after applying Theorem M and asserting $\eta_j \to 0$, whereas it is already needed at the start to deduce $T_j = (d_j^2 T_j)/d_j^2 \le d_j^2 T_j \to 0$ (required both for Theorem M and for $\eta_j \to 0$).
    **Classification:** MINOR.

11. **Section 4.6, *General form*, lines 3 to 4** ("With the numerical best constants $C_{14}=32.73$, $C_{15}=192$ and Theorem M: $K\approx9.06\cdot10^5$, $c\approx1.05\cdot10^{-3}$ [NUMERICAL]. With Theorem S and Theorem Q (3.9): $c\approx10^{-14}$"):
    **What is wrong:** The value $c \approx 10^{-14}$ (specifically $1.26 \cdot 10^{-14}$) uses the proved constants $C_{14}=8000, C_{15}=6000$, not the numerical best constants $C_{14}=32.73, C_{15}=192$ from the previous sentence (which give $K \approx 8.25 \cdot 10^{23}$ and $c \approx 1.10 \cdot 10^{-12}$). The silent switch back to $(8000, 6000)$ is not stated.
    **Classification:** MINOR.

12. **Section 4.7, line 1 and paragraph 2** ("Suppose not: models $H_j$ with $d_j^2T_j/\sqrt{r_j}\to0$" and "so $c_B=\min(\varepsilon',1,K'^{-1/2})$"):
    **What is wrong:** In line 1, the contradiction sequence implicitly restricts to $r_j > 0$ (since $d^2 T_E \ge c_B \sqrt{r_E}$ is trivial when $r_E = 0$). In paragraph 2, deducing $c_B = \min(\varepsilon', 1, K'^{-1/2})$ from the region $\{T_E \le \varepsilon',\, d^2 T_E \le 1\}$ implicitly uses $d \ge 1$ (for the case $T_E > \varepsilon'$) and $r_E \le 1$ (for both $T_E > \varepsilon'$ and $d^2 T_E > 1$) without stating them.
    **Classification:** MINOR.

## Checks requested

1. **Arithmetic of $K_A$ and Section 4 constants:** Verified exact.
   Gram constants in 4.2: $\gamma_4^2 = 192$ (from $H_3^{-1}$ diagonal $9, 192, 180$; odd block $18, 36$), $\gamma_6^2 = 6480$ (from $H_4^{-1}$ diagonal $16, 1200, 6480, 2800$; odd block $72, 900, 600$), $\gamma_7^2 = 29400$ (from $M_4^{-1}$ diagonal $200, 8100, 29400, 9800$).
   Lemma 4.1: $12\gamma_6 < 972 < 1000$, $6\gamma_4 < 84 < 100$; all coefficient formulas match (4.0); $5750^2 + 2000^2 + 2\cdot 2750^2 + 2050^2 = 56\,390\,000 < 56\,400\,100 = 7510^2 < 8000^2$.
   Lemma 4.2: $4\sqrt{11}\gamma_7 = \sqrt{5\,174\,400} \approx 2274.73 < 2400$; $b_1 = -\frac{1}{4}(G_1+G_3+G_5+G_7) - b_3$ matches (4.0); $3600 + 2400 = 6000$.
   Section 4.6 ($C_{14}=8000, C_{15}=6000$):
   Term 1: $16\pi C_{14} = 128000\pi \approx 402123.86$.
   Term 2: $\frac{8001 \cdot (4\pi)^{3/2}\sqrt{2}}{3} = 2667 \cdot 8\sqrt{2}\pi^{3/2} \approx 168016.84$, with $8\sqrt{2}\pi^{3/2}/3 \approx 20.99948$.
   Term 3: $\frac{(4\pi)^2}{24} = \frac{2\pi^2}{3} \approx 6.57974$.
   Total: $K_A = 12000 \times 570147.278 = 6.84177 \cdot 10^9 \approx 6.842 \cdot 10^9$, $c_A = K_A^{-1/2} = 1.20897 \cdot 10^{-5} \approx 1.209 \cdot 10^{-5}$.
   General form formula $2C_{15}[4C_{14}C_0C_1 + \frac{C_{14}+1}{3}(2C_0)^{3/2}C_1^{1/2} + \frac{C_0^2}{6}]$ and numerical best-constant check ($C_{14}=32.73, C_{15}=192 \implies K \approx 9.063 \cdot 10^5, c \approx 1.050 \cdot 10^{-3}$) are exact.

2. **Sequence form of Theorem A ($d_j$ may vary, $d_j^2 T_j \to 0$):** Follows, provided $d_j \ge 1$ (automatic for any non-constant integer-degree trigonometric polynomial Hamiltonian, since $\deg n_j = -1$ rules out $d_j = 0$). Specifically: $d_j \ge 1$ forces $T_j \le d_j^2 T_j \to 0$, so Theorem M applies independently of $d_j$ and gives $\lambda_j^2 \le (2\pi + o(1))T_j$ and $\eta_j^2 \le (2 + o(1))T_j \to 0$; multiplying the first bound by $2d_j^2$ gives $L_j^2 = 2d_j^2\lambda_j^2 \le (4\pi + o(1))d_j^2 T_j \to 0$ even if $d_j \to \infty$ (the $o(1)$ error from Theorem M multiplies $d_j^2 T_j$, not $d_j^2$ alone). All constants $C_K, C_{14}, C_{15}, \varkappa$ in Proposition 4.5 are independent of $d_j$, so $\omega_j \to 0$, and $d_j \ge 1$ gives $d_j^2, d_j^3 \le d_j^4$ in the final step.

## Final verdicts

1. Lemma 3.6: PROVED MODULO (S), Lemma 3.4, (3.3), item 3 after Step 2, and Fix 1 (tangential operator $P_{TS^2}(-\Delta_{S^2})$ and $V \cdot p = 0$).
2. Lemma 3.7: PROVED MODULO Lemma 3.3(c), $p_j = o(\lambda_j)$, and Fix 2 (order of $L^2(K)$ bound before weak $L^2(K)$ limit).
3. Lemma 3.8: PROVED MODULO (3.2), Lemma 3.3(d), Lemma 3.6, and Lemma 3.7.
4. Section 3.7 (Assembly / Theorem M): PROVED MODULO Lemmas 3.1 to 3.8 and Fix 5 (ensuring Lemma 3.3(a) or Poincaré covers general $B_\rho$).
5. Section 3.9 (Matching with qgeo): PROVED MODULO cited Theorems R, S, Q, Lemma 3.1, and Fix 8 ($C_0$ collision and stray $1/d^2$).
6. Section 3.10 (Matching with RW): PROVED MODULO cited Rupflin and Woodward estimates as transcribed in rw_check.md.
7. Section 3.11 (Summary table): PROVED MODULO Sections 3.7, 3.9, 3.10.
8. Lemma 4.1: PROVED.
9. Lemma 4.2: PROVED.
10. Lemma 4.3: PROVED.
11. Lemma 4.4: PROVED.
12. Proposition 4.5: PROVED MODULO Lemma 2.1.
13. Section 4.6 (Theorem A and $K_A$): PROVED MODULO Theorem M, Lemma 2.1, and $d_j \ge 1$.
14. Section 4.7 (Theorem B): PROVED MODULO Theorem A and $r_j \le 1$ (and for the direct version, Corollary M' and Lemma 2.1).
