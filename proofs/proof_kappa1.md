# The range 1 constant is 31/48

Date: 2026-11-27. Companion to [proof.md](proof.md), [proof_unconditional.md](proof_unconditional.md), [proof_general.md](proof_general.md), [disp_theory.md](disp_theory.md). Nothing here was read by an independent expert.

Labels on every claim.

1. **[NEW, PROVEN]**: every step is written out below and I checked it line by line. The statement is not in the earlier files.
2. **[INHERITED]**: proved in one of the companion files. I reread the proof for this note. It has not been reviewed by an outside expert, and my result is exactly as strong as it is.
3. **[CITED]**: a classical fact, quoted.
4. **[COMPUTER ASSISTED]**: a finite computation in exact arithmetic (sympy polynomial identities, Python `fractions.Fraction` inequalities), no floating point in any decision. The script is named.
5. **[NUMERICAL]**: floating point, not part of any proof.

## 0. Result in short

1. **Theorem K [NEW, PROVEN from INHERITED and COMPUTER ASSISTED steps listed in Section 9].** For every sequence of real trigonometric polynomial maps h_j: T² → R³ \ {0} with harmonics |rx|, |ry| ≤ 1, |deg(h_j/|h_j|)| = 1 and r_j → 0,

   liminf T_j / r_j ≥ 31/48.

   With Theorem 1 of proof.md (limsup T*_1(r)/r ≤ 31/48) this gives lim_{r→0} T*_1(r)/r = 31/48 exactly. The limit exists. No hypothesis (H), no symmetry assumption on the sequence or on the minimiser.
2. **Proposition R [NEW, PROVEN from INHERITED Corollary U2 and Lemma B].** The sharp reduced bound of proof.md Theorem 2, liminf T/r ≥ (a/(πℓ²))·J(q, f), holds for every sequence with bounded T/r, in every range d, without hypothesis (H). The limit pair (q, f) automatically has an isotropic nondegenerate zero of f at the bubble point and q conformal there.
3. **Classification at range 1 [NEW, PROVEN from INHERITED lemmas].** After translation and scaling the limit f of a sequence with bounded T/r is one of p_A = (A+1) − A(cos kx + cos ky) − (1−A) cos kx cos ky with A ≥ 0. For A > 0 the reduced bound is κ(A) = max(2, 4A)·J_min(A)/π with the closed form of disp_theory.md Proposition 6. The boundary case A = 0 (two zeros, where the reduced functional alone is valid but too weak: its minimum is 5/9 at b = 1/6) is treated separately and gives liminf T/r ≥ 1.
4. **Proposition 5 [COMPUTER ASSISTED, exact rational arithmetic].** κ(A) > 31/48 for every A > 0 with A ≠ 1/2, and κ(1/2) = 31/48. The script is `cert_kappa1.py`. This replaces the unproved monotonicity of disp_theory.md Section 6. Monotonicity is not used; the inequality is certified directly.
5. **Equality case [NEW, PROVEN].** A sequence with T_j/r_j → 31/48 has, along every subsequence that converges in the sense of Proposition R, the limit pair of proof.md Section 1: p = p_{1/2} and q = q_b with b = 11/32, up to adding a multiple of p to q.
6. No sequence with limit below 31/48 exists. One side finding **[NUMERICAL]**: the stored optimiser minima `out_twoband_d1_r*.npy` are not minima of T at fixed true gap ratio. They sit at A ≈ 0.4534, and the explicit A = 1/2 family has T/r lower by about one percent at the same true r (Section 6). This does not affect any proof.
7. What is open is in Section 7. Where an error would most likely be is in Section 8.

## 1. Setup and what is taken over

h: T² → R³ \ {0} is a real trigonometric polynomial map with harmonics |rx|, |ry| ≤ d, n = h/|h|, |deg n| = 1, T = (1/8π)∫|∇n|² − 1, r = min|h|/max|h|. z = kx + i ky, ∂_z = (∂_x − i∂_y)/2. T and r do not change under h ↦ c·R·h (c > 0, R a rotation), under translations of k, and under the reflection ky ↦ −ky. All these maps preserve the class.

Conventions [INHERITED: proof.md (Ö1), (Ö2); proof_unconditional.md (S1), (S2)]. A sequence is scaled so that max|h_j| = 1, so r_j = min|h_j|. If liminf T_j/r_j < ∞ a subsequence has T_j/r_j → L < ∞, hence T_j → 0. The reflection ky ↦ −ky is applied where needed so that

T_j = ∫ e_j d²k, e_j = (2/π)|∂_z w_j|²/(1 + |w_j|²)² ≥ 0, w = (h₁ + i h₂)/(|h| + h₃).

For h = (ρq, h₃) and D = |h| + h₃ this is e = (ρ²/2π)|D∂_z q − q∂_z D|²/(|h|² D²).

Results used, all [INHERITED]:

(U2) proof_unconditional.md, Theorem U (Step 1 with item 2 for the C^∞ blow-up, Step 4) and Corollary U2 (the formula for a, using |h_j(c_j)|/M_j → S₀). If T_j/r_j stays bounded, then on a subsequence h_j → f·e_∞ in every C^k norm with f ≥ 0, max f = 1, and there are points c_j → k₀, scales λ_j → 0, a rotation R with R·e_∞ = ẑ, a number μ ≠ 0 and a constant S₀ > 0 such that, with M_j = sup_{|κ|≤1}|h_j(c_j + λ_jκ)|,

R·h_j(c_j + λ_jκ)/M_j → S₀·B_μ(κ) in C^∞ on compact sets, B_μ(κ) = (2μκ, |μκ|² − 1),

and f(k₀) = 0, Hess f(k₀) = a·I with a = lim 2S₀|μ|²M_j/λ_j² > 0.

(LB) proof_general.md, Lemma B with Lemma B1. Gauge: let e_j be the unit eigenvector for the largest eigenvalue of ∫h_j h_jᵀ with e_j → e_∞, and rotate so that e_j = ẑ. Then h_j = (m_j, f_j) with ∫f_j m_j = 0, m_j ≢ 0, ρ_j = ‖m_j‖_{L²} → 0, q_j = m_j/ρ_j → q on a subsequence, ‖q‖ = 1, ∫fq = 0, and

liminf T_j/ρ_j² ≥ J(q, f)/2π, J(q, f) = ∫_{f>0} |∂_z(q/f)|² d²k ∈ (0, ∞].

The inequality holds in every frame in which h_j → f·ẑ. Positivity of J needs the gauge. Lemma B1: if ∂_z(q/f) = 0 on a nonempty open set, then q = c·f.

(A3) proof_general.md, Lemma A3. At a nondegenerate zero k₁ of f, on any subsequence, after passing to a further subsequence, either (α) sup_{B(k₁,δ)}|w_j| is bounded in j for some δ > 0, or (β) a Belavin Polyakov bubble forms at k₁: n_j(k¹_j + λ¹_jκ) → N_{μ₁}(κ) in C¹ on compact sets with k¹_j → k₁, λ¹_j → 0.

(L2) disp_theory.md, Lemma 2 (restated and reproved as Lemma 3.2 below).

(P6) disp_theory.md, Proposition 6: closed form of J(A, b) for A > 1/2 [COMPUTER ASSISTED there, `exact_J_A.py`, rerun for this note, all assertions pass], and proof.md Proposition 1 for A = 1/2 [COMPUTER ASSISTED there, `exact_J.py`].

(T1) proof.md, Theorem 1: limsup_{r→0} T*_1(r)/r ≤ 31/48.

## 2. Proposition R: the sharp reduced bound for every sequence

**Proposition R. [NEW, PROVEN, uses (U2) and (LB)]** Let d ≥ 1 and let h_j be maps of range d with |deg n_j| = 1, max|h_j| = 1, r_j → 0 and T_j/r_j → L < ∞. Then there are a subsequence and rotations R_j, converging to a rotation, such that for h̃_j = R_j h_j = (m_j, f_j) (same T_j, r_j):

(R0) h̃_j → (0, 0, f), f ≥ 0, max f = 1; m_j = ρ_j q_j with ρ_j = ‖m_j‖_{L²} → 0, q_j → q, ‖q‖ = 1, ∫fq = 0.

(R1) There is k₀ with f(k₀) = 0 and Hess f(k₀) = a·I, a > 0.

(R2) q(k₀) = 0, ∂_z̄ q(k₀) = 0 and ℓ := |∂_z q(k₀)| > 0.

(R3) r_j ≤ (ρ_j²ℓ²/(2a))·(1 + o(1)).

(R4) L ≥ (a/(πℓ²))·J(q, f), with J(q, f) = ∫_{f>0}|∂_z(q/f)|². In particular J(q, f) < ∞.

Proof.

Step 1, one frame. Take the subsequence, the limit f·e_∞ and the bubble datum of (U2). Let R_j be rotations with R_j e_j = ẑ (e_j the eigenvector of (LB)) and R_j → R′ with R′e_∞ = ẑ. The sequence h̃_j = R_j h_j is again a sequence of range d maps with the same T_j, r_j and degree, it converges to f·ẑ, and it is in the gauge of (LB). This gives (R0) on a subsequence. Both R and R′ send e_∞ to ẑ, so R′ = R_z(φ₀)·R for a rotation R_z(φ₀) about the z axis, and R_z(φ₀)B_μ = B_{μe^{iφ₀}}. Since R_j → R′ and M_j is rotation invariant,

h̃_j(c_j + λ_jκ)/M_j → S₀·B_{μ′}(κ) in C^∞ on compact sets, |μ′| = |μ|. (2.1)

(R1) is part of (U2); f and its Hessian do not depend on the frame.

Step 2, reading off the transverse part. The transverse part of (2.1) is ρ_j q_j(c_j + λ_jκ)/M_j → 2S₀μ′κ in C¹ near κ = 0. The value and the two Wirtinger derivatives at κ = 0 give, with χ_j = ρ_jλ_j/M_j > 0,

(ρ_j/M_j)·q_j(c_j) → 0, χ_j·∂_z q_j(c_j) → 2S₀μ′, χ_j·∂_z̄ q_j(c_j) → 0. (2.2)

All q_j lie in a fixed finite dimensional space and q_j → q, so q_j → q in C¹, and c_j → k₀. Hence ∂_z q_j(c_j) → ∂_z q(k₀) and ∂_z̄ q_j(c_j) → ∂_z̄ q(k₀). By (U2), M_j/λ_j² → a/(2S₀|μ|²) ∈ (0, ∞). Therefore

ρ_j²/M_j = χ_j²·(M_j/λ_j²). (2.3)

Step 3, ℓ > 0. Suppose ∂_z q(k₀) = 0. Then the second relation in (2.2) forces χ_j → ∞, so ρ_j²/M_j → ∞ by (2.3), that is M_j = o(ρ_j²). Since r_j = min|h_j| ≤ |h_j(c_j)| ≤ M_j, r_j = o(ρ_j²). By (LB) in the gauge, T_j ≥ ρ_j²·(c − o(1)) with c = J(q, f)/2π > 0 (or T_j/ρ_j² → ∞). So T_j/r_j → ∞, contradicting L < ∞. Hence ℓ > 0.

Step 4, (R2) and (R3). With ℓ > 0, (2.2) gives χ_j → χ = 2S₀|μ|/ℓ ∈ (0, ∞). Then ∂_z̄ q(k₀) = lim χ_j⁻¹·o(1) = 0, and q(k₀) = lim q_j(c_j) = lim o(M_j/ρ_j) = lim o(λ_j/χ_j) = 0. From (2.3), ρ_j²/M_j → (4S₀²|μ|²/ℓ²)·(a/(2S₀|μ|²)) = 2aS₀/ℓ². Finally |h_j(c_j)|/M_j → |S₀B_{μ′}(0)| = S₀, so

r_j ≤ |h_j(c_j)| = M_j S₀·(1 + o(1)) = (ρ_j²ℓ²/(2a))·(1 + o(1)).

Step 5, (R4). By (LB), T_j ≥ ρ_j²·(J(q, f)/2π)·(1 − o(1)) if J < ∞, and T_j/ρ_j² → ∞ if J = ∞. With (R3), T_j/r_j ≥ (T_j/ρ_j²)·(2a/ℓ²)·(1 − o(1)). So J = ∞ contradicts L < ∞, and otherwise L ≥ (a/(πℓ²))·J(q, f). ∎

Remarks.

1. This is the conclusion of proof.md Theorem 2 without hypothesis (H). Compared with Theorem U it keeps the whole far field integral J instead of the Cauchy Schwarz bound J ≥ ℓ²/a².
2. Frame independence. Replacing q by q + c·f (a different frame, to first order) changes neither ℓ (because ∇f(k₀) = 0) nor ∂_z(q/f), so the bound does not depend on the gauge. The gauge is used only to exclude q = c·f in Step 3.
3. Proposition R holds for every bubble datum of the kind in (U2), because Steps 1 to 5 use nothing else about (c_j, λ_j).
4. J is taken over {f > 0}. If f has zeros other than k₀, the bound (R4) is valid but need not be sharp: J is only lower semicontinuous (proof_general.md Section 6). This matters in Section 3.5.

## 3. Range 1: all admissible limit pairs

From now on d = 1 and (q, f, k₀, a, ℓ) are as in Proposition R.

### 3.1 Normal form

Replace h̃_j by h̃_j(· + k₀); the class, T and r are unchanged. So k₀ = 0. Put p = f/a and q̃ = e^{−iφ}q/ℓ, where ∂_z q(0) = ℓe^{iφ}. Then p is a real trigonometric polynomial of range 1 with p(0) = 0, ∇p(0) = 0, Hess p(0) = I, p ≥ 0, and max p =: P = 1/a. The general real range 1 polynomial with these three conditions at 0 is [PROVEN: nine coefficients, six linear conditions]

p = (A+1) − A(cos kx + cos ky) − (1−A) cos kx cos ky + s₁ sin kx (1 − cos ky) + s₂ sin ky (1 − cos kx),

with real A, s₁, s₂. Let

Q = {q̃ complex trigonometric polynomial of range 1: q̃(0) = 0, ∂_z q̃(0) = 1, ∂_z̄ q̃(0) = 0}.

Since J(q, f) = (ℓ²/a²)·J(q̃, p), (R4) reads

L ≥ (P/π)·J(q̃, p), q̃ ∈ Q, J(q̃, p) = ∫_{p>0}|∂_z(q̃/p)|² < ∞. (3.1)

No parity or lattice symmetry of q̃ or p is assumed at this point.

### 3.2 The cubic term of p must vanish

**Lemma 3.2. [INHERITED: disp_theory.md Lemma 2; the part used here is reproved]** If (s₁, s₂) ≠ 0, then J(q̃, p) = ∞ for every q̃ ∈ Q.

Proof. Near 0, p = |z|²/2 + p₃ + O(|z|⁴) with p₃ = (s₁ x y² + s₂ x² y)/2, and q̃ = z + q₂ + O(|z|³) with q₂ = αz² + βzz̄ + γz̄². From x y² = −(z³ − z²z̄ − zz̄² + z̄³)/8 and x² y = (z³ + z²z̄ − zz̄² − z̄³)/(8i), the coefficient of z³ in p₃ is c₃ = −(s₁ + i s₂)/16 ≠ 0. Expanding 1/p = 2/|z|² − 4p₃/|z|⁴ + O(1),

q̃/p = 2/z̄ + g + R, g = 2q₂/|z|² − 4zp₃/|z|⁴,

with g homogeneous of degree 0 and R = O(|z|), ∇R = O(1). The term of g containing c₃ is −4c₃(z/z̄)², the other terms are multiples of z/z̄, 1 and z̄/z. So ∂_z g = −8c₃ z/z̄² + c′/z̄ + c″ z̄/z², three terms with angular dependence e^{3iθ}, e^{iθ}, e^{−3iθ} divided by |z|, orthogonal on every circle. Since ∂_z(2/z̄) = 0 for z ≠ 0 and ∂_z R is bounded,

∫_{ε<|z|<δ₀}|∂_z(q̃/p)|² ≥ ( (2π·64|c₃|²·log(δ₀/ε))^{1/2} − C )² → ∞ as ε → 0.

p > 0 on a punctured neighbourhood of 0 (nondegenerate minimum), so this region lies in {p > 0}. ∎

Consequence. By (3.1), s₁ = s₂ = 0 and p = p_A. At the corner (π, π), p_A = 4A, so p ≥ 0 forces A ≥ 0. With t = tan(kx/2), s = tan(ky/2),

p_A = 2(t² + s² + 2A t²s²)/((1+t²)(1+s²)) [PROVEN: direct expansion],

so for A > 0 the only zero of p_A is k = 0, and for A = 0 the zeros are 0 and (π, π). p_A is affine in cos kx and in cos ky, so its maximum is at a corner: P = max(2, 4A).

So every range 1 sequence with bounded T/r has, after the normalisations above, a limit pair (q̃, p_A) with A ≥ 0 and q̃ ∈ Q. Zero curves, rank one zeros and the cubic deformations do not occur.

### 3.3 A > 0: the minimum over all q̃ is attained at q_b

q_b = (1−b)(sin kx + i sin ky) + b(sin kx cos ky + i sin ky cos kx), J(A, b) = ∫_{T²}|∂_z(q_b/p_A)|².

**Lemma 3.3. [INHERITED: disp_theory.md Section 6, "Minimiser in q"; rechecked, the averaging written out]** For A > 0, min_{q̃∈Q} J(q̃, p_A) = min_{b∈R} J(A, b).

Proof. Let Q_fin = {q̃ ∈ Q: J(q̃, p_A) < ∞}. By the expansion in Lemma 3.2 with p₃ = 0, Q_fin is the affine subspace α = γ = 0; it contains every q_b. On Q_fin, J is a nonnegative quadratic function on a finite dimensional real affine space, so it attains its minimum, and the set M of minimisers is a nonempty affine subspace. Three maps:

σ₁q(k) = −q(−k), σ₂q(k) = −i·q(Rk) with R(kx, ky) = (−ky, kx), σ₃q(k) = conj q(kx, −ky).

Each is real affine, maps Q to Q and preserves J(·, p_A) [PROVEN: p_A is invariant under k ↦ −k, R and ky ↦ −ky; in complex notation Rk = iz, so ∂_z(σ₂q) = (∂_z q)∘R and ∂_z̄(σ₂q) = −(∂_z̄ q)∘R; ∂_z(σ₃q)(z) = conj((∂_z q)(z̄)); and |∂_z(σq/p_A)| is |∂_z(q/p_A)| composed with a measure preserving map]. Also σ₂² = σ₁, σ₂⁴ = 1 and σ₃σ₂ = σ₂⁻¹σ₃ [PROVEN: both sides send q to i·conj q(ky, kx)]. Take q ∈ M. Then q′ = (q + σ₂q + σ₂²q + σ₂³q)/4 ∈ M is fixed by σ₂, and q″ = (q′ + σ₃q′)/2 ∈ M is fixed by σ₃ and still by σ₂ (σ₂σ₃q′ = σ₃σ₂⁻¹q′ = σ₃q′). A fixed point of σ₁ = σ₂² is odd: q″ = α sin kx + β sin ky + γ sin kx cos ky + ε cos kx sin ky. σ₂ gives β = iα, ε = iγ. σ₃ gives α, γ real. ∂_z q″(0) = 1 gives α + γ = 1. So q″ = q_b with b = γ. ∎

### 3.4 The closed form for all A > 0

L_n(t) := ∫₀¹ s^{2n}/(1 + t s²) ds for t > −1, L := L₀. So L(t) = arctan(√t)/√t for t > 0, L(0) = 1, L(t) = artanh(√−t)/√−t for −1 < t < 0. Each L_n is positive and strictly decreasing in t, and L_n = 1/(2n+1) − t·L_{n+1} [PROVEN: 1/(1+x) = 1 − x/(1+x)]. In particular

L = 1 − t/3 + t²/5 − t³·L₃. (3.2)

**Lemma 3.4. [(P6) INHERITED for A > 1/2; extension to 0 < A < 1/2 NEW, PROVEN]** For every A > 0 with A ≠ 1/2, with t = 2A − 1 and L = L(t),

J(A, b)/π = j₀ + j₁b + j₂b²,

j₀ = [(20A⁴ − 24A³ + 9A² − 2A + 2)/(12A) − 2A(A−1)²L]/(2A−1)²,

j₁ = [2(4A³ − 7A² + 3A − 1)/(3A) − 4A(A−1)L]/(2A−1)²,

j₂ = [2(3A² − 2A + 1)/(3A) + 4A(A−1)L]/(2A−1)².

Moreover, for all A > 0 including A = 1/2 [COMPUTER ASSISTED: exact polynomial division, `cert_kappa1.py` Part A],

A·j_k = ρ_k(t) − A²σ_k·t·L₃(t), (3.3)

ρ₀ = (69 + 20t + 7t² + 10t³ − 6t⁴)/240, ρ₁ = −(22 − 3t − 2t² + 3t³)/30, ρ₂ = (32 + 7t − 2t² + 3t³)/30,

σ₀ = −2(A−1)², σ₁ = −4(A−1), σ₂ = 4(A−1), A = (1+t)/2.

At t = 0 this gives j₀ = 23/40, j₁ = −22/15, j₂ = 32/15, which is proof.md Proposition 1.

Proof of the extension to A < 1/2. For real A > 0, J(A, b) = ∫ N·conj(N)/p_A⁴ with N = p_A∂_z q_b − q_b∂_z p_A. Write p_A = p₀ + A·g with g = (1 − cos kx)(1 − cos ky) ≥ 0 and N = N₀ + A·N₁, N₀, N₁ trigonometric polynomials independent of A. For complex A define F(k; A) = (N₀ + AN₁)·conj(N₀ + conj(A)·N₁)/(p₀ + Ag)⁴. This is a rational function of A for each k ≠ 0 and equals the integrand for real A.

1. Denominator. For Re A > 0, |p₀ + Ag| ≥ p₀ + Re(A)·g ≥ min(1, Re A)·(p₀ + g) = min(1, Re A)·(2 − cos kx − cos ky) ≥ min(1, Re A)·(2/π²)|k|² on [−π, π]².
2. Numerator. For real A ≥ 0 the pair (q_b, p_A) has q_b = z + O(|z|³) (odd) and p_A = |z|²/2 + O(|z|⁴) (even), so N = O(|z|⁴) [PROVEN: the local Taylor expansion at 0, the same four lines as at the start of the proof of disp_theory.md Lemma 1; only the expansion is used, not the lemma, whose hypothesis fails at A = 0]. Taking A = 0 and A = 1 gives N₀ = O(|z|⁴) and N₁ = O(|z|⁴). So |N₀ + AN₁| ≤ C(1 + |A|)|k|⁴.
3. Hence |F(k; A)| is bounded on T² × K for every compact K in {Re A > 0}, F(k; ·) is holomorphic there for each k ≠ 0, and A ↦ ∫F d²k is holomorphic on {Re A > 0} [CITED: Morera, or differentiation under the integral].
4. The right side j₀ + j₁b + j₂b² is holomorphic on {Re A > 0} \ {1/2}, because L(2A − 1) = ∫₀¹ ds/(1 + (2A−1)s²) is holomorphic where 2A − 1 ∉ (−∞, −1].
5. Both sides agree on (1/2, ∞) by (P6). The set {Re A > 0} \ {1/2} is connected. By the identity theorem they agree on it, in particular on (0, 1/2).
6. The point A = 1/2. For A ≠ 1/2, (3.3) is the closed form rewritten with (3.2) (exact algebra, Part A of the script). The three coefficients of the polynomial b ↦ J(A, b)/π are holomorphic at A = 1/2 by item 3, and the right side of (3.3) is holomorphic there. So (3.3) holds at A = 1/2 by continuity, and Proposition 1 of proof.md (the values 23/40, −22/15, 32/15) is an independent cross check, not an extra assumption. ∎

[NUMERICAL] check: closed form against quadrature at A = 0.1, 0.3, 0.45, 0.8, 2 and b = 0, 0.4, 1 agrees to 3·10⁻¹⁰ (Section 6).

**Definition.** For A > 0, Φ(A) = J_min(A)/π = min_b J(A, b)/π = j₀ − j₁²/(4j₂), and κ(A) = max(2, 4A)·Φ(A). Here j₂ > 0 [PROVEN: j₂·π = ∫|∂_z((q₁ − q₀)/p_A)|², which vanishes only if q₁ − q₀ = c·p_A by Lemma B1; q₁ − q₀ is odd and nonzero, p_A is even].

By (3.1), Lemma 3.2 and Lemma 3.3: if the limit pair has A > 0, then

L ≥ κ(A). (3.4)

### 3.5 A = 0: two zeros

For A = 0, p₀ = 1 − cos kx cos ky has the two zeros 0 and k₁ = (π, π), both with Hessian I, and p₀(k + k₁) = p₀(k). The bubble zero is one of them; after a translation by k₁ if necessary it is 0, as in Section 3.1. Here (3.1) alone is not enough: J(q_b, p₀) is finite for every b because the poles of q_b/p₀ at 0 and at k₁ are both antiholomorphic, while J(A, b) → ∞ as A → 0 for b ≠ 1/2. The second zero has to be controlled by the map itself.

**Lemma 3.5. [NEW, PROVEN, uses (A3) and the Stokes argument of proof_general.md Proposition D, both INHERITED]** If the limit pair has A = 0, then L ≥ 1.

Proof.

Step 1, no second bubble. By (2.1), n_j(c_j + λ_jκ) → N_{μ′}(κ) in C¹ on compact sets, so the energy (1/2)∫|∇n_j|² over B(c_j, ϱλ_j) tends to the energy of N_{μ′} on the disc of radius ϱ, which tends to 4π as ϱ → ∞. If alternative (β) of (A3) held at k₁ on a subsequence, the same would hold on discs around k¹_j → k₁, disjoint from the first ones for large j, and liminf (1/2)∫|∇n_j|² ≥ 8π. But the energy is 4π(1 + T_j) → 4π. So (α) holds: |w_j| ≤ W on B(k₁, δ₁) for all large j. (This is the argument of Corollary A2 of proof_general.md.)

Step 2, q̃ and Dq̃ vanish at k₁. Write ζ = k − k₁ and u = q̃/p₀; near k₁, p₀ = |ζ|²/2 + O(|ζ|⁴).

Case q̃(k₁) ≠ 0. Then |∂_z u| ≥ c|ζ|⁻³ near k₁ and J(q̃, p₀) = ∞, contradicting (3.1).

Case q̃(k₁) = 0 and Dq̃(k₁) ≠ 0. Write q̃ = α₁ζ + β₁ζ̄ + O(|ζ|²). Then u = 2α₁/ζ̄ + 2β₁/ζ + O(1) and ∂_z u = −2β₁/ζ² + O(|ζ|⁻¹). If β₁ ≠ 0 this is not square integrable at k₁ and J = ∞, again contradicting (3.1). If β₁ = 0, then α₁ ≠ 0 and ∮_{|ζ|=δ} u dz̄ = −4πi·α₁ + O(δ). In the original variables u = (a e^{−iφ}/ℓ)·q/f, and w_j/ρ_j → q/(2f) = (ℓe^{iφ}/(2a))·u uniformly on the circle |ζ| = δ (where f > 0). By Step 1, w_j is smooth with |w_j| ≤ W on the closed disc for δ < δ₁. Cauchy Schwarz for ∂_z w_j/(1+|w_j|²) and (1+|w_j|²) on the disc, and Stokes in the form |∫_B ∂_z w d²k| = (1/2)|∮_{∂B} w dz̄|, give

T_j ≥ ∫_{B(k₁,δ)} e_j ≥ (2/π)·|(1/2)∮_{|ζ|=δ} w_j dz̄|² / (πδ²(1 + W²)²),

so liminf T_j/ρ_j² ≥ (2ℓ²/a²)·(|α₁| − Cδ)²/(δ²(1 + W²)²) for every small δ, with C independent of δ. The left side does not depend on δ, so T_j/ρ_j² → ∞, and with (R3), T_j/r_j → ∞. Contradiction.

So q̃(k₁) = 0 and Dq̃(k₁) = 0.

Step 3, q̃ is determined. Write q̃ = (α sin kx + β sin ky + γ sin kx cos ky + ε cos kx sin ky) + (c₀ + c₁ cos kx + c₂ cos ky + c₃ cos kx cos ky + c₄ sin kx sin ky), the general element of the nine dimensional space.

1. Dq̃(0) = z: α + γ = 1, β + ε = i.
2. Dq̃(k₁) = 0: the linear part at k₁ is (γ − α)x + (ε − β)y, so γ = α = 1/2, ε = β = i/2. The odd part is q_{1/2}.
3. q̃(0) = 0 and q̃(k₁) = 0: c₀ + c₁ + c₂ + c₃ = 0 and c₀ − c₁ − c₂ + c₃ = 0, so c₀ = −c₃, c₂ = −c₁.
4. J < ∞ at 0: by the expansion of Lemma 3.2 with p₃ = 0, the z² and z̄² coefficients of q̃ at 0 vanish. The quadratic part of the even part is −c₃(x² + y²)/2 − c₁(x² − y²)/2 + c₄xy, whose z² and z̄² coefficients are −c₁/4 ∓ i c₄/4. So c₁ = c₄ = 0.

Hence q̃ = q_{1/2} − c₃·p₀ and J(q̃, p₀) = J(q_{1/2}, p₀).

Step 4, the value. With t = tan(kx/2), s = tan(ky/2): q_{1/2} = 2(t + is)/((1+t²)(1+s²)) and p₀ = 2(t² + s²)/((1+t²)(1+s²)), so

u = q_{1/2}/p₀ = 1/(t − is), ∂_z u = (s² − t²)/(4(t − is)²), |∂_z u|² = (t² − s²)²/(16(t² + s²)²),

using ∂_x t = (1+t²)/2 and ∂_y s = (1+s²)/2. With d²k = 4 dt ds/((1+t²)(1+s²)),

J(q_{1/2}, p₀) = (1/4)∫∫_{R²} (t² − s²)² / ((t² + s²)²(1+t²)(1+s²)) dt ds.

In polar coordinates t = ϱ cos θ, s = ϱ sin θ the integrand is cos²2θ/((1 + ϱ²cos²θ)(1 + ϱ²sin²θ)), and ∫₀^∞ ϱ dϱ/((1 + ϱ²cos²θ)(1 + ϱ²sin²θ)) = ln|cot θ|/cos 2θ (from ∫₀^∞ dv/((1+av)(1+bv)) = ln(a/b)/(a − b)). So the double integral is ∫₀^{2π} cos 2θ·ln|cot θ| dθ = 4∫₀^{π/2} cos 2θ·ln cot θ dθ, and integration by parts gives ∫₀^{π/2} cos 2θ·ln cot θ dθ = [sin 2θ·ln cot θ/2]₀^{π/2} + ∫₀^{π/2} dθ = π/2. Therefore

J(q_{1/2}, p₀) = (1/4)·2π = π/2.

Step 5. P = 2, so (3.1) gives L ≥ (2/π)·(π/2) = 1. ∎

[NUMERICAL] J(q_{1/2}, p₀)/π = 0.500000000 on the grid, and the closed form gives κ(10⁻²) = 0.9613, κ(10⁻⁴) = 0.99916, κ(10⁻⁶) = 0.999987, consistent with κ(0⁺) = 1. The lemma does not use this continuity.

## 4. Proposition 5: the one variable inequality

**Proposition 5. [COMPUTER ASSISTED, exact rational arithmetic, `cert_kappa1.py`]** κ(A) > 31/48 for all A > 0 with A ≠ 1/2, and κ(1/2) = 31/48. Equivalently Φ(A) > 31/96 on (0, 1/2) and A·Φ(A) > 31/192 on (1/2, ∞).

Proof.

Step 1, reduction. Since j₂ > 0, Φ(A) ≥ c is equivalent to 4j₂(j₀ − c) − j₁² ≥ 0. Put

Δ_I(A) = 4j₂(j₀ − 31/96) − j₁², Δ_II(A) = 4j₂(j₀ − 31/(192A)) − j₁².

To prove: Δ_I > 0 on (0, 1/2) and Δ_II > 0 on (1/2, ∞). At A = 1/2 both vanish (4·(32/15)·(23/40 − 31/96) = (22/15)²), which is κ(1/2) = 31/48.

Step 2, exact identities [COMPUTER ASSISTED, Part A of the script: sympy, polynomial arithmetic over Q, all divisions exact with zero remainder]. Write M = L₃(t). From (3.3):

A²Δ_I = t·E_I(t, M), A²Δ_II = t·E_II(t, M),

E_I = −M²(t⁸ + 2t⁷ − t⁶ − 4t⁵ − t⁴ + 2t³ + t²)/4 + M(t⁷/10 + t⁶/30 − 17t⁵/120 + 223t⁴/480 + 37t³/80 − 11t²/20 − 101t/240 + 5/96) − t⁶/100 + t⁵/75 − 17t⁴/1800 − 73t³/800 + 93t²/800 + 761t/7200 − 497/7200,

E_II = −M²(t⁸ + 2t⁷ − t⁶ − 4t⁵ − t⁴ + 2t³ + t²)/4 + M(t⁷/10 + t⁶/30 − 17t⁵/120 + 17t⁴/120 + 67t³/480 − 109t²/480 − 47t/480 + 5/96) − t⁶/100 + t⁵/75 − 17t⁴/1800 − 2t³/75 + 527t²/7200 + 923t/3600 + 4463/7200.

E_I(0, 1/7) = −97/1575 and E_II(0, 1/7) = 988/1575 (L₃(0) = 1/7). From the form with L (A·t²·j_k = r_k + A²σ_k L, r_k the numerators in Lemma 3.4 times A):

A²t⁴Δ_II = A⁷·W(ε, L), ε = 1/A, W = L·U(ε, L) + ε·V(ε),

U = 80/3 − 160ε/3 + 53ε²/3 + 50ε³/3 − 91ε⁴/12 − ε⁵/12 + L(−32 + 80ε − 64ε² + 16ε³),

V = 56/9 − 33ε²/2 + 121ε³/6 − 299ε⁴/24 + 47ε⁵/12 − 31ε⁶/72,

A²t⁴Δ_I = A·Y₁(A, Λ), Λ = A·L,

Y₁ = 17/36 − 5A/6 − 49A²/36 + 53A³/9 − 31A⁴/3 + 56A⁵/9 + Λ(−8/3 + 21A/2 − 179A²/6 + 208A³/3 − 74A⁴ + 80A⁵/3) + Λ²(16A − 64A² + 80A³ − 32A⁴).

Step 3, sign conditions. It is enough to show:

(B1) E_I(t, L₃(t)) < 0 for t ∈ [−(99/100)², 0]. Then Δ_I = t·E_I/A² > 0 for 199/20000 ≤ A < 1/2.

(B3) Y₁(A, A·L) > 0 for 0 < A ≤ 199/20000. Then Δ_I = Y₁/(A·t⁴) > 0 there.

(B2) E_II(t, L₃(t)) > 0 for t ∈ [0, 1]. Then Δ_II > 0 for 1/2 < A ≤ 1.

(B2′) W(1/A, L) > 0 for 1 ≤ A ≤ 65/2.

(B4) U > 0 and V > 0 for A ≥ 65/2. Then W = L·U + ε·V > 0 because L > 0 and ε > 0.

Step 4, the certificate [COMPUTER ASSISTED, Part B of the script; every number is a Python `Fraction`, every decision is an exact comparison of rationals].

1. Bounds for polynomials. On a box [x₀, x₁] × [y₀, y₁] with x₀, y₀ ≥ 0, a monomial c·x^i y^j is at least c·x₀^i y₀^j if c > 0 and at least c·x₁^i y₁^j if c < 0; upper bounds are the reverse. Summing gives rational lower and upper bounds for the polynomial on the box. For t < 0 the variable is τ = −t ≥ 0.
2. Enclosures. For rational h > 0, arctan h is enclosed between two rationals by the alternating Taylor series (arguments at most 1/2 in modulus) after the reductions arctan h = π/4 + arctan((h−1)/(h+1)) for 1/2 < h < 2 and arctan h = π/2 − arctan(1/h) for h ≥ 2, with π from Machin's formula 16 arctan(1/5) − 4 arctan(1/239). For rational x ≥ 1, ln x = n ln 2 + 2 artanh((y−1)/(y+1)) with y = x/2ⁿ ∈ [1, 2), and artanh(u) for 0 ≤ u ≤ 1/3 is enclosed by its partial sum and the geometric tail bound u^{2n+1}/((2n+1)(1 − u²)). All enclosures are rounded outward to multiples of 2⁻¹⁶⁰. This gives enclosures of L(h²) = arctan(h)/h and L(−g²) = ln((1+g)/(1−g))/(2g) at rational h, g, and of L₃ = (1 − t/3 + t²/5 − L)/t³ at t = h² and t = −g² by (3.2). Since L and L₃ are decreasing in t, the range of L or L₃ over a cell is enclosed by the enclosures at its two endpoints. L₃(0) = 1/7 is used exactly.
3. Cells. The intervals are bisected until the bound has the required sign on every cell.

| piece | A range | variables on a cell | certified | cells | smallest certified margin |
|---|---|---|---|---|---|
| B3 | (0, 199/20000] | A ∈ [0, 199/20000], Λ ∈ [0, Λ₀], Λ₀ ≤ 0.026760 (the script uses an exact rational upper enclosure) | Y₁ ≥ 0.3923 | 1 | 0.3923 |
| B1 | [199/20000, 1/2] | g ∈ [0, 99/100], τ = g², M = L₃(−g²) | E_I < 0 | 519 | 1.5·10⁻⁵ |
| B2 | [1/2, 1] | h ∈ [0, 1], t = h², M = L₃(h²) | E_II ≥ 0.4807 | 1 | 0.4807 |
| B2′ | [1, 65/2] | h ∈ [1, 8], ε = 2/(1+h²), L = L(h²) | W > 0 | 103 | 2.2·10⁻² |
| B4 | [65/2, ∞) | ε ∈ [0, 2/65], L ∈ [0, L₁], L₁ = arctan(8)/8 ≤ 0.180806 (exact rational upper enclosure in the script) | U ≥ 19.22, V ≥ 6.206 | 1 | |

For B3 the bound on Λ = A·L for A ≤ A₀ = 199/20000, that is g = √(1−2A) ≥ g₀ = 99/100, is [PROVEN]: with x = 1 − g ∈ (0, 1/100], A = x(1+g)/2 ≤ x and L = ln((1+g)/(1−g))/(2g) ≤ ln(2/x)/(2g₀), so Λ ≤ x·ln(2/x)/(2g₀) ≤ (1/100)·ln(200)/(2g₀) =: Λ₀, because x·ln(2/x) is increasing on (0, 2/e). The script uses a rational upper enclosure of ln 200.

The script prints "ALL CERTIFIED" (output in `out_cert_kappa1.txt`, run time about 2 seconds). ∎

Checks on the certificate, not part of the proof [NUMERICAL]. (a) The four polynomial forms E_I, E_II, W, Y₁ were compared with Δ_I and Δ_II computed from the closed forms with 50 digit arithmetic and with L, L₃ computed by quadrature of their defining integrals, at 11 values of A between 0.004 and 60: relative differences below 10⁻⁴². (b) The rational enclosures of arctan, of the logarithm, of π and of L₃ contain the 50 digit values at 12 test points, with widths below 10⁻⁴¹. (c) Two false statements (E_II > 0.63 on [0, 1], and E_I + 0.07 < 0 on the range of B1) are rejected by the same code. (d) Cell logic: for 300 random cells in each of B1, B2, B2′ and three points per cell, the 50 digit values of the cell variables lie in the box built from the endpoint enclosures, and the 50 digit value of the polynomial lies between the certified lower and upper bounds. Script: `cert_kappa1_validate.py`.

Remark (exact local behaviour) [PROVEN from Step 2]. Φ(A) − 31/96 = t·E_I/(4A²j₂) and κ(A) − 31/48 = t·E_II/(A·j₂) for A ≥ 1/2. With j₂(1/2) = 32/15 the one sided derivatives of κ at A = 1/2 are

κ′(1/2 − 0) = −97/840 = −0.11548, κ′(1/2 + 0) = 247/210 = 1.17619,

in agreement with the numerical slopes −0.115 and +1.176 of disp_theory.md Section 6. The minimum of κ is a kink where the maximum of p_A moves from the points (π, 0), (0, π) to the point (π, π). It is not a stationary point, so no monotonicity or convexity statement is needed, and none is claimed. Also κ(1) = 4/3 (there σ_k = 0: j₀ = 5/12, j₁ = −2/3, j₂ = 4/3).

## 5. Theorem K

**Theorem K. [NEW, PROVEN from Proposition R, Lemmas 3.2 to 3.5, Proposition 5]** Let h_j: T² → R³ \ {0} be real trigonometric polynomial maps with harmonics |rx|, |ry| ≤ 1, |deg n_j| = 1 and r_j → 0. Then liminf T_j/r_j ≥ 31/48.

Proof. If the liminf is infinite there is nothing to prove. Otherwise take a subsequence with T_j/r_j → L < ∞ (L is the liminf), normalise max|h_j| = 1 and fix the orientation by the reflection. Proposition R and Section 3.1 give, on a further subsequence, a limit pair (q̃, p) with q̃ ∈ Q and L ≥ (P/π)·J(q̃, p). By Lemma 3.2, p = p_A with A ≥ 0. If A > 0, then L ≥ κ(A) by (3.4), and κ(A) ≥ 31/48 by Proposition 5. If A = 0, then L ≥ 1 > 31/48 by Lemma 3.5. ∎

**Corollary K1. [NEW, PROVEN]** lim_{r→0} T*_1(r)/r = 31/48. This holds for T*_1(r₀) defined as the infimum of T over range 1 models with gap ratio exactly r₀, and also for the definition with the constraint r ≥ r₀. (`twoband.py` constrains a smoothed ratio, so its output is an upper bound for T*_1, not T*_1 itself; see Section 6 item 5.)

Proof. Lower bound: as in Corollary U1 of proof_unconditional.md. Take r_i → 0 realising the liminf and near minimisers h_i with T(h_i) ≤ T*_1(r_i) + r_i/i. For the first definition r(h_i) = r_i and Theorem K applies. For the second, r(h_i) ≥ r_i; if r(h_i) → 0 on a subsequence, Theorem K gives liminf T(h_i)/r(h_i) ≥ 31/48 and T(h_i)/r_i ≥ T(h_i)/r(h_i); if r(h_i) ≥ c > 0, then T(h_i) is bounded below by a positive constant [INHERITED: patch in Corollary U1] and T(h_i)/r_i → ∞. Upper bound: (T1); the family of proof.md Theorem 1 takes every small value of r, so it bounds both definitions. ∎

**Corollary K2 (equality case). [NEW, PROVEN]** If T_j/r_j → 31/48 along a range 1 sequence, then every limit pair obtained from a subsequence as in Proposition R and Section 3.1 is p = p_{1/2} = 3/2 − (cos kx + cos ky)/2 − (cos kx cos ky)/2 and q̃ = q_{11/32} + c·p_{1/2} for some complex c.

Proof. The chain L ≥ (P/π)J(q̃, p_A) ≥ κ(A) ≥ 31/48 must consist of equalities, and A = 0 is excluded by Lemma 3.5. κ(A) = 31/48 forces A = 1/2 (Proposition 5). J(q̃, p_{1/2}) = J_min means q̃ is a minimiser. For a minimiser q* and any q̃ ∈ Q_fin, J(q̃) = J(q*) + ∫|∂_z((q̃ − q*)/p)|², so q̃ is a minimiser if and only if ∂_z((q̃ − q*)/p) = 0, that is q̃ − q* = c·p (Lemma B1). And q* = q_b with b = −j₁/(2j₂) = 11/32, unique because j₂ > 0. ∎

The constant c is the residual frame freedom (Remark 2 after Proposition R). So the optimal profile at leading order is unique: the pair of proof.md Section 1. Its C4 and parity symmetry is a conclusion here, not an assumption.

## 6. Numerical checks

None of this is part of a proof. All on CPU. `check_kappa1.py` (about 2.5 minutes in total, the parts can be run separately), output in `out_check_kappa1.txt`.

1. Closed form of J(A, b) against a midpoint grid with Richardson extrapolation (1024, 2048), at A = 0.1, 0.3, 0.45, 0.8, 2 and b = 0, 0.4, 1: largest difference 3·10⁻¹⁰. This covers both signs of 2A − 1.
2. Minimum over all nine harmonic q̃ ∈ Q by least squares (`kappa_scan.kappa`, grids 256 and 512, Richardson) against κ(A): A = 0.1: 0.81645726 both; 0.3: 0.69103786 both; 0.45: 0.65277645 both; 0.5: 0.64583333 both; 0.8: 1.02894498 both; 2: 3.75464274 against 3.75464275. This is Lemma 3.3.
3. A = 0: J(q_{1/2}, p₀)/π = 0.500000000.
4. Explicit family h = (ρ q_b, p_A − ρ²/2) with b = b*(A): T/r at ρ = 0.2, 0.1, 0.05, 0.025 (true minimum and maximum of |h|, grid 768).

| A | T/r | κ(A) |
|---|---|---|
| 0.3 | 0.67952, 0.68691, 0.68968, 0.69061 | 0.69104 |
| 0.4534 | 0.64006, 0.64798, 0.65085, 0.65180 | 0.65223 |
| 0.5 | 0.63373, 0.64159, 0.64445, 0.64541 | 0.64583 |
| 0.6 | 0.75156, 0.76092, 0.76437, 0.76554 | 0.76606 |

Each row tends to κ(A) from below, and A = 1/2 is the lowest. So the reduced value is attained for every A (this is disp_theory.md Theorem D with λ = η = 0), and Theorem K says that nothing goes lower.

5. Stored optimiser minima `out_twoband_d1_r*.npy`. For the six smallest r, I extracted the far field component (eigenvector gauge of (LB)), its minimum point, Hessian, and the transverse part.

| true r | T/r | A_eff | p(π,0)/a | Hessian anisotropy | b_eff |
|---|---|---|---|---|---|
| 0.004504 | 0.64314 | 0.45338 | 2.00000 | 4·10⁻⁹ | 0.3550 |
| 0.005315 | 0.64183 | 0.45345 | 2.00000 | 9·10⁻¹⁰ | 0.3550 |
| 0.006271 | 0.64049 | 0.45348 | 2.00034 | 3·10⁻⁴ | 0.3562 |
| 0.014342 | 0.62971 | 0.45379 | 2.00000 | 3·10⁻⁹ | 0.3554 |
| 0.016923 | 0.62676 | 0.45387 | 2.00000 | 3·10⁻⁹ | 0.3554 |
| 0.019968 | 0.62348 | 0.45395 | 2.00000 | 4·10⁻⁸ | 0.3554 |

The stored minima are exactly of the form (ρ q_b, p_A − μ) (s₁, s₂, the Hessian anisotropy and the non conformal part of Dm are below 2·10⁻⁷ in five of the six files; the third file is an outlier at the 10⁻³ level), but with A_eff ≈ 0.4534, not drifting towards 1/2, and b_eff = 0.355 close to b*(0.4534) = 0.3544. The explicit family at the same true r, optimised over (b, μ):

| true r | A = A_eff | A = 1/2 |
|---|---|---|
| 0.004504 | T/r = 0.64313 | T/r = 0.63692 |
| 0.005315 | T/r = 0.64182 | T/r = 0.63566 |

So the stored points are reproduced by the family at A = 0.4534, and the family at A = 1/2 is lower by about one percent at the same true r. My reading: `twoband.py` constrains a smoothed gap ratio (power mean with exponent 60), which rewards an isolated maximum of |h| (A < 1/2) over the degenerate maximum along the lines kx = π, ky = π at A = 1/2. The stored curve is therefore an upper bound for T*_1(r) that would converge to κ(0.4534) = 0.6522, not to 31/48, if continued with the same A. Consequences: the entries of the README table and of proof_unconditional.md Section 9 A for d = 1 at small r are upper bounds, not values of T*_1; T*_1(0.0045)/0.0045 ≤ 0.6369. I did not rerun the optimiser with a true minimum and maximum, and I did not edit those files.

## 6b. Review record

2026-11-27. An independent Opus referee read the note and the inherited statements, reran the certificate, and redid the quadrature of J(A, b), the full minimisation over Q_fin and the A = 0 integral with its own code (agreement to 8 digits). No fatal finding and no gap; five presentation points, four patched above. Codex was not available. A second referee, Gemini 4 Neon through agy (reading only, no code run, `out_agy_referee.txt`), also found no fatal error or gap; its two textual points (the "further subsequence" quantifier in (A3), two decimals in the Step 4 table rounded the wrong way) are patched. No outside expert has read it.

## 7. What remains open

1. Outside review. Theorem K rests on Theorem U and Corollary U2 of proof_unconditional.md (with Lemma A, Lemma 3, Proposition 4, Lemma 5 there), on Lemma B, Lemma B1 and Lemma A3 of proof_general.md, and on Theorem 1 of proof.md. I reread them and found no error, but none has been read by an independent expert. Theorem K is proved relative to them.
2. Corrections to the limit. T*_1(r) = (31/48)r + o(r) is now proved. The size and the sign of the next term are not; that T*_1(r)/r approaches 31/48 from below is numerical only. In the A = 1/2 family with b = 11/32 and μ = ρ²/2 fixed (an upper bound for T*_1, not T*_1 itself) the data of Section 6 item 4 give 31/48 − T/r ≈ 0.0121, 0.0042, 0.0014, 0.0004 at r ≈ 0.0101, 0.0025, 0.00063, 0.00016, between r^{0.75} and r^{0.9}; a form like r·log(1/r) is not excluded. [NUMERICAL]
3. Range d ≥ 2. Proposition R gives the sharp reduced bound for every d. What is missing for the exact constant is the analogue of Section 3: the classification of limit pairs with finite J, and above all the control of additional zeros of f. At range 1 the only such case was A = 0, with one extra nondegenerate zero, and Lemma 3.5 handled it with (A3). For d ≥ 2 the candidates of proof.md Section 4b have zero curves away from the bubble (f = (1 − T_d(c))/d²), where (A3) does not apply, the reduced integral J over {f > 0} is not the limit of T/ρ², and the minimisation over (q, f) has many more parameters. Not attempted here.
4. Displaced orbitals (disp_theory.md). Proposition R is for the same site functional. The corresponding statement for T(h, δ) (Proposition L without (H′)) would need Theorem U for ñ, which is not written.
5. A human proof of Proposition 5. The inequality is certified by exact arithmetic on 625 cells. A proof by hand would need, for example, sharp rational bounds on L₃; I did not look for one.

## 8. Where an error would most likely be

In decreasing order of my own doubt.

1. The inherited chain behind (U2). Everything in Proposition R depends on the blow up limit S₀·B_μ at an isotropic zero and on a = lim 2S₀|μ|²M_j/λ_j². If Theorem U has a gap (its own Section 10 names Lemma A, Lemma 3 Steps d and e, and the termination of the descent in Proposition 4), Theorem K falls back to the class (H) of proof.md, where it still holds by Theorem 2 of proof.md together with Sections 3 and 4 of this note.
2. Lemma 3.5 (A = 0), Step 2. It combines (A3) with a Stokes argument on a small disc around the second zero. The inequality used there needs |w_j| ≤ W on the whole disc, which is exactly alternative (α). If (A3) failed in some way not covered by its two alternatives, the case A = 0 would be open. It is one isolated limit, f = (1 − cos kx cos ky)/2 up to translation.
3. The closed form (P6). It comes from sympy's exact integration in `exact_J_A.py`. It is tied to an independent computation at A = 1/2 (`exact_J.py`), and to quadrature at 15 points to 3·10⁻¹⁰. Proposition 5 has margin zero only at A = 1/2, where the value is the independently computed 31/48 and the two one sided slopes are far from zero, so a small error in the closed form away from 1/2 would not change the conclusion; an error that changes the slopes at 1/2 would be visible in item 4 of Section 6.
4. The certificate code. The enclosures are my own code (Taylor series with explicit remainders, exact fractions). It was validated against 50 digit values and by two negative controls, but it was not checked by a second implementation such as Arb.
5. Proposition R, Step 1: the passage from the frame of (U2) to the gauge frame of (LB). I see no problem (rotations converging to a rotation about the bubble axis only change the phase of μ), but it is the place where two different normalisations from two files meet.
6. Lemma 3.3: the claim that the three maps preserve Q, J and p_A, and the relation σ₃σ₂ = σ₂⁻¹σ₃. Checked by hand and confirmed by the least squares in Section 6 item 2 (which uses no symmetry) to 8 digits at six values of A.

## 9. Dependency list

Theorem K depends on, and only on:

1. (U2): Theorem U and Corollary U2 of proof_unconditional.md [INHERITED], with their own dependencies listed in Section 7 there.
2. (LB): Lemma B and Lemma B1 of proof_general.md [INHERITED].
3. (A3): Lemma A3 of proof_general.md [INHERITED], used only in Lemma 3.5.
4. Proposition R [NEW, PROVEN].
5. Lemma 3.2 [INHERITED, reproved], Lemma 3.3 [INHERITED, rechecked].
6. Lemma 3.4: Proposition 6 of disp_theory.md and Proposition 1 of proof.md [COMPUTER ASSISTED, sympy exact integration], extension to A < 1/2 [NEW, PROVEN], identity (3.3) [COMPUTER ASSISTED, exact].
7. Lemma 3.5 [NEW, PROVEN], with an elementary exact integral.
8. Proposition 5 [COMPUTER ASSISTED, exact rational arithmetic].

Corollary K1 depends in addition on Theorem 1 of proof.md [INHERITED] and on the patch in Corollary U1 [INHERITED]. No floating point computation enters any proof.

## 10. Files

1. `proof_kappa1.md`: this file.
2. `cert_kappa1.py`, `out_cert_kappa1.txt`: the certificate for Proposition 5 and the identities (3.3) (about 2 seconds). It imports `closed_form` from `exact_J_A.py`, so the certified formulas are the ones that script asserts.
3. `cert_kappa1_validate.py`: the four checks on the certificate listed after Proposition 5 (50 digit comparison, enclosure tests, negative controls, cell logic; under a minute).
4. `check_kappa1.py`, `out_check_kappa1.txt`: the numerical checks of Section 6 (about 2.5 minutes for all five; `python check_kappa1.py 1 2 3`, `python check_kappa1.py 4` and `python check_kappa1.py 5` run the parts separately).

No existing file was modified.
