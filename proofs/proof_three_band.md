# Three bands, nearest neighbour hopping: the middle band has T of order (D/W)², with proofs

Date: 2026-11-27. Companion to [three_band.md](three_band.md) (Sections 2, 3, 3b, numerical claims) and [proof_nband.md](proof_nband.md) (lower bounds). Written by a Fable agent in one session. Second review (2026-11-27): the session lead read Theorem 1 line by line; Gemini 4 Neon through agy refereed the whole file by reading (`out_agy_referee_three.txt`): Theorem 1, Proposition 2, Theorem 3 and Corollary 4 accepted as stated; Corollary 5 had three fixable gaps and two minor points, patched and marked [patch]. No outside expert has read it. Review record: a reviewer model saw the plan before writing and the finished draft, inside the same session, and its remarks are worked in. There was no independent referee, and no outside expert has read it.

Labels. [PROVEN]: every step is written out below. [CITED]: a standard theorem, or a result of proof_nband.md or proof_unconditional.md, named, not reproved here. [NUMERICAL]: computed, not proven. [CONJECTURE]: believed, with the reason given, not proven.

## 0. Result in short

Model: H(k) = [[m, 0, −q̄], [0, −m, ρ], [−q, ρ, −κm]], q = sin k_x + i·sin k_y, m = μ(2 − cos k_x − cos k_y), with μ > 0, κ > 1, ρ > 0. Three orbitals at the same position, nearest neighbour hopping only. Put

c_κ = (1 + (1 + 8/(κ−1))^{1/2})/4, ρ₁ = 2μ/((κ+3)μ² + c_κ), D₀(k) = |q|² + 2(κ−1)m².

1. **Theorem 1** [PROVEN]. For every 0 < ρ ≤ ρ₁ the middle band is isolated, its gap is D = ρ exactly (not only ρ(1 + O(ρ²))), attained at k = 0 and nowhere else, and its Chern number is −1 in the convention (N2) of proof_nband.md, which is +1 in the convention of three_band.py. The total width satisfies |W(ρ) − W₀| ≤ 2ρ.
2. **Lemma 3** [PROVEN]. At ρ = 0 the two gaps g₊, g₋ of the level −m satisfy g₊·g₋ = D₀, so H at ρ = 0 is gapped at every k ≠ 0. This is referee item (iii) of three_band.md.
3. **Proposition 2** [PROVEN]. Section 3b as a statement: H′ = H + m·1 has, for 0 < ρ ≤ ρ₁, middle band width w(ρ) ≤ C_w·ρ² with w/ρ² → sup_k 2m/D₀, lower indirect gap exactly ρ and upper indirect gap exactly ρ − w(ρ).
4. **Theorem 3** [PROVEN]. T/ρ² → c(μ, κ) = (2/π)∫_{T²}(|∂_z̄a|² + |∂_z̄b|²) d²k + μ²/6 as ρ → 0, with a = q̄/D₀, b = 2m/D₀; the integral converges. This is the exact limit of Section 3 of three_band.md, not only an upper bound. The neck region is handled by one pointwise inequality (Lemma 8): on a fixed disc |k| ≤ ε₀ the excess density differs from the core profile μ²ρ⁶|k|⁴/(ρ² + |k|²)⁵ by at most C₀ρ², uniformly in ρ. This is referee item (i).
5. **Corollary 4** [PROVEN]. T/r² → c·W₀² with r = D/W, and there are r₀, C₁ such that every r ∈ (0, r₀] is the gap ratio of a member of the family with T ≤ C₁·r².
6. **Corollary 5** (statement (c)) [PROVEN given the CITED results]. For three orbitals at the same position with nearest neighbour hopping, the smallest T at gap ratio r lies between c′·r²/log(1/r) and C₁·r² for small r. The upper bound is proved here. The lower bound is Corollary A1 of proof_nband.md. Without the logarithm the lower bound c·r² holds in the class of bands with a bubble at the gap scale (Theorem C there), and the family belongs to that class (Lemma 9 here). The two band law is linear in r (Theorem U of proof_unconditional.md).
7. **Not proved**: the rate of T/ρ² → c. Numerically c − T/ρ² ≈ ρ²·(A·log(1/ρ) + B) [NUMERICAL]. The values 0.4499 and 0.4501 in the table of three_band.md at ρ = 0.05 and 0.035 are low by 1e-4 and 4e-4 because of the grid; the graded quadrature of Section 7 gives 0.44997 and 0.45054, and 0.4511644 at ρ = 0.001 against c = 0.4511653.

## 1. Setup, conventions, cited facts

(S1) Model. As above. The entries of H are trigonometric polynomials with frequencies (±1, 0), (0, ±1) and 0, so the hopping range is d = 1 in the sense of (N1) of proof_nband.md, and only nearest neighbours occur. H is 2π periodic in each k_i without gauge factors: the orbitals sit at the same position. Eigenvalues E₁(k) ≤ E₂(k) ≤ E₃(k). The middle band is the band of E₂. D = min_k min(E₂ − E₁, E₃ − E₂), W = max_k E₃ − min_k E₁, r = D/W.

(S2) Geometry, as in (N2) of proof_nband.md. P the eigenprojector of E₂, Q = 1 − P, ψ a local unit eigenvector, z = k_x + i·k_y, ∂_z̄ = (∂_x + i∂_y)/2, ∂_z = (∂_x − i∂_y)/2,

e_z = |Q∂_zψ|², e_z̄ = |Q∂_z̄ψ|², tr g = 2(e_z + e_z̄), F = 2(e_z̄ − e_z) = −2·Im⟨∂_xψ|Q|∂_yψ⟩, ∫F = 2πC.

T = (1/2π)∫tr g − 1 for a band with |C| = 1.

(S3) Orientation. Throughout, C is the Chern number in the convention (N2). The plaquette formula in three_band.py computes ∂_xA_y − ∂_yA_x with A = Im⟨ψ, ∂ψ⟩, which is +2·Im⟨∂_xψ|Q|∂_yψ⟩ = −F. So three_band.py prints −C. If C = −1 then ∫e_z = ∫e_z̄ + π and

T = (1/2π)(2∫e_z + 2∫e_z̄) − 1 = (2/π)∫e_z̄ d²k. (1.1)

So for C = −1 the excess is e_z̄, and a band that is holomorphic in z (e_z̄ ≡ 0) is the ideal one. This is the formula T = (2/π)∫‖(1−P)∂_z̄u‖² of three_band.md.

(S4) Density from an unnormalised vector. Let u(k) be smooth, nonzero, in the eigenline. Then ψ = u/|u| locally, and Q∂ψ = Q∂u/|u| because the derivative of 1/|u| multiplies u, which Q kills. With the Lagrange identity |a|²|b|² − |⟨a, b⟩|² = Σ_{i<j}|a_ib_j − a_jb_i|² for a, b ∈ C³:

e_z̄ = (|u|²|∂u|² − |⟨u, ∂u⟩|²)/|u|⁴ = Σ_{i<j}|u_i∂u_j − u_j∂u_i|²/|u|⁴, ∂ = ∂_z̄ applied to the components. (1.2)

The same holds for e_z with ∂ = ∂_z.

(S5) Cited facts.

(K1) Cauchy interlacing: if A is Hermitian 3 × 3 with eigenvalues E₁ ≤ E₂ ≤ E₃ and B is a 2 × 2 principal submatrix with eigenvalues β₁ ≤ β₂, then E₁ ≤ β₁ ≤ E₂ ≤ β₂ ≤ E₃.

(K2) Weyl: the ordered eigenvalues of Hermitian matrices satisfy |E_j(A) − E_j(B)| ≤ ‖A − B‖.

(K3) Analytic perturbation theory, (C8) of proof_nband.md, in several real variables: a simple eigenvalue of a real analytic Hermitian matrix family and its eigenprojector are real analytic functions of the parameters (implicit function theorem for the characteristic polynomial at a simple root, then the Riesz projection).

(K4) Zero count, (F6) of proof_nband.md: if σ = ηψ is a section of the band with isolated zeros, then C is the sum of the winding numbers of the coefficient η around the zeros. Derivation, rechecked here for the sign: ω = dη/η + ⟨ψ, dψ⟩ does not depend on the frame, dω = (⟨∂_xψ, ∂_yψ⟩ − ⟨∂_yψ, ∂_xψ⟩)dx∧dy = 2i·Im⟨∂_xψ|Q|∂_yψ⟩dx∧dy = −iF·dx∧dy, and Stokes on the torus minus small discs gives −2πi·C = −2πi·Σ ind.

(K5) Riesz projection: P = (1/2πi)∮(ζ − H)^{−1}dζ over a circle that separates one eigenvalue from the others.

(K6) ∫₀^∞ X²/(1 + X)⁵ dX = B(3, 2) = Γ(3)Γ(2)/Γ(5) = 1/12.

## 2. Exact algebra

Notation used everywhere: S = (((κ+1)m/2)² + |q|²)^{1/2}, ε_± = (1−κ)m/2 ± S (the eigenvalues of the block [[m, −q̄], [−q, −κm]]), g₊ = ε₊ + m, g₋ = −m − ε₋.

**Lemma 1 (interlacing).** [PROVEN, uses (K1)] For all k and all real ρ:

1. E₁ ≤ −m ≤ E₂ ≤ m ≤ E₃.
2. E₁ ≤ −κm.
3. If m > 0 then E₂ ≤ −m + ρ²/((κ−1)m).

Proof. The principal submatrix of H on (e₁, e₂) is diag(m, −m), and m ≥ 0. (K1) gives item 1. The principal submatrix on (e₂, e₃) is [[−m, ρ], [ρ, −κm]] with eigenvalues λ_± = −(1+κ)m/2 ± (((κ−1)m/2)² + ρ²)^{1/2}. By (K1), E₁ ≤ λ₋ ≤ E₂ ≤ λ₊ ≤ E₃. Now λ₋ ≤ −(1+κ)m/2 − (κ−1)m/2 = −κm, which is item 2. For m > 0 and a = (κ−1)m/2 > 0, (a² + ρ²)^{1/2} ≤ a + ρ²/(2a), so λ₊ ≤ −m + ρ²/((κ−1)m), which is item 3. ∎

**Lemma 2 (characteristic equation).** [PROVEN] Let f(E) = det(E − H). Then

f(E) = (E − m)[(E + m)(E + κm) − ρ²] − |q|²(E + m) = −(E + m)·N_E + ρ²(m − E), N_E = |q|² + (m − E)(E + κm). (2.1)

So E is an eigenvalue if and only if (E + m)·N_E = ρ²(m − E). In the shifted variable s = E + m,

F(s) = f(s − m) = s[(s − 2m)(s + (κ−1)m) − |q|²] − ρ²(s − 2m). (2.2)

Further f(−m) = 2mρ² and f(m) = −2m|q|².

Proof. E − H = [[E−m, 0, q̄], [0, E+m, −ρ], [q, −ρ, E+κm]]. Expanding along the first row: (E−m)[(E+m)(E+κm) − ρ²] + q̄·[0·(−ρ) − (E+m)q]. This is the first form. Collecting the terms with the factor (E + m): −(E+m)[|q|² − (E−m)(E+κm)] − ρ²(E−m), which is the second form. (2.2) is the first form with E − m = s − 2m and E + κm = s + (κ−1)m, regrouped as (E+m)[(E−m)(E+κm) − |q|²] − ρ²(E−m). The two values follow by substitution. ∎

**Lemma 3 (ρ = 0: gapped away from k = 0).** [PROVEN] At ρ = 0 the eigenvalues are ε₋ ≤ −m ≤ ε₊, and

g₊·g₋ = D₀, g₊ + g₋ = 2S, g₋ − g₊ = (κ−3)m.

Hence g₊ > 0 and g₋ > 0 at every k ≠ 0, with min(g₊, g₋) ≥ D₀/(2S), and g₊ = g₋ = 0 at k = 0.

Proof. At ρ = 0, e₂ decouples with eigenvalue −m and the rest is the block with eigenvalues ε_±; ε₊ + ε₋ = (1−κ)m, ε₊ε₋ = −κm² − |q|². So g₊g₋ = −(ε₊ + m)(ε₋ + m) = −[ε₊ε₋ + m(ε₊ + ε₋) + m²] = κm² + |q|² − (1−κ)m² − m² = |q|² + 2(κ−1)m². The sum and difference are immediate. Two real numbers with sum 2S ≥ 0 and product D₀ ≥ 0 are both nonnegative, and both positive if D₀ > 0. Each is at most 2S, so the smaller is at least D₀/(2S). Since κ > 1, D₀ = 0 forces q = 0 and m = 0; m = 0 means cos k_x = cos k_y = 1, that is k = 0. ∎

Remark. The other three zeros of q, namely (π, 0), (0, π), (π, π), have m ≥ 2μ > 0, so D₀ > 0 there. At κ = 1, D₀ = |q|² vanishes at these points, which is why κ > 1 is needed.

**Lemma 4 (a lattice inequality).** [PROVEN] For all k: |q|² ≥ m(2μ − m)/μ².

Proof. Let α = 1 − cos k_x and β = 1 − cos k_y, both in [0, 2]. Then sin²k_x = α(2 − α), so |q|² = 2(α + β) − α² − β² ≥ 2(α + β) − (α + β)² because αβ ≥ 0. With m = μ(α + β) the right side is (m/μ)(2 − m/μ). ∎

**Lemma 5 (three sign tests).** [PROVEN] Let s_j = E_j + m be the eigenvalues of H + m·1, and ρ > 0. For every k:

1. F(−ρ) = ρ[D₀ + (κ−1)mρ] ≥ 0, and therefore s₁ ≤ −ρ.
2. F(ρ) = ρ[(κ−1)mρ − D₀]. If D₀ ≥ (κ−1)mρ then s₂ ≤ ρ ≤ s₃.
3. F(ρ + 2m) = (κ+3)mρ² + 2(κ+1)m²ρ − (ρ + 2m)|q|². If |q|² ≥ (κ+3)mρ then s₂ ≤ ρ + 2m ≤ s₃.

Proof. The values, from (2.2):

F(−ρ) = −ρ[(ρ + 2m)(ρ − (κ−1)m) − |q|²] + ρ²(ρ + 2m) = −ρ[ρ² + (3−κ)mρ − 2(κ−1)m² − |q|²] + ρ³ + 2mρ² = ρ[(κ−1)mρ + D₀].

F(ρ) = ρ[(ρ − 2m)(ρ + (κ−1)m) − |q|²] − ρ²(ρ − 2m) = ρ[ρ² + (κ−3)mρ − 2(κ−1)m² − |q|²] − ρ³ + 2mρ² = ρ[(κ−1)mρ − D₀].

F(ρ + 2m) = (ρ + 2m)[ρ(ρ + (κ+1)m) − |q|²] − ρ³ = (κ+1)mρ² + 2mρ² + 2(κ+1)m²ρ − (ρ + 2m)|q|².

The sign logic. F(σ) = (σ − s₁)(σ − s₂)(σ − s₃) with real s₁ ≤ s₂ ≤ s₃ (coinciding roots allowed). Two rules follow.

(R1) If F(σ) ≥ 0 and σ < s₂, then s₁ ≤ σ. Reason: (σ − s₂)(σ − s₃) > 0, so σ − s₁ ≥ 0.

(R2) If F(σ) ≤ 0 and σ > s₁, then s₂ ≤ σ ≤ s₃. Reason: (σ − s₂)(σ − s₃) ≤ 0.

By Lemma 1, s₂ ≥ 0. Item 1: −ρ < 0 ≤ s₂, so (R1) gives s₁ ≤ −ρ. Item 2: F(ρ) ≤ 0 and ρ > 0 > s₁ by item 1, so (R2) applies. Item 3: under the hypothesis, (ρ + 2m)|q|² ≥ (κ+3)mρ² + 2(κ+3)m²ρ ≥ (κ+3)mρ² + 2(κ+1)m²ρ, so F(ρ + 2m) ≤ 0, and ρ + 2m > 0 > s₁, so (R2) applies. ∎

**Lemma 6 (the eigenvector).** [PROVEN] Let E = E₂(k) and N = N_E = |q|² + (m − E)(E + κm). Then

V(k) = (ρ·q̄, N, ρ·(m − E))

satisfies (H − E)V = 0. Moreover N ≥ |q|² ≥ 0, and V(k) = 0 if and only if q = 0 and E₂ = m.

Proof. Row 1 of (H − E)V: (m − E)ρq̄ − q̄·ρ(m − E) = 0. Row 2: −(E + m)N + ρ²(m − E) = f(E) = 0 by (2.1). Row 3: −q·ρq̄ + ρN − (κm + E)·ρ(m − E) = ρ[N − |q|² − (m − E)(E + κm)] = 0. By Lemma 1, m − E ≥ 0 and E + κm ≥ (κ−1)m ≥ 0, so N ≥ |q|². If V = 0 then q = 0 and m = E. Conversely q = 0 and E = m give N = 0 and V = 0. ∎

## 3. Theorem 1: isolation, exact gap, Chern number

**Theorem 1.** [PROVEN] Let μ > 0, κ > 1 and 0 < ρ ≤ ρ₁ = 2μ/((κ+3)μ² + c_κ), c_κ = (1 + (1 + 8/(κ−1))^{1/2})/4. Then:

1. E₁(k) < E₂(k) < E₃(k) for every k.
2. E₂ − E₁ ≥ ρ and E₃ − E₂ ≥ ρ for every k, with equality in either one only at k = 0, where the spectrum is {−ρ, 0, ρ}. So D = ρ exactly.
3. The Chern number of the middle band is C = −1 in the convention (N2), that is +1 as printed by three_band.py. In particular |C| = 1 and (1.1) holds.
4. |W(ρ) − W₀| ≤ 2ρ, where W₀ = max_k ε₊ − min_k ε₋ ≥ 4(κ+1)μ is the total width at ρ = 0. So r = ρ/W(ρ).

Proof. Item 1 follows from item 2.

Item 2, the point k = 0. There m = q = 0 and H = [[0, 0, 0], [0, 0, ρ], [0, ρ, 0]] with eigenvalues −ρ, 0, ρ and middle eigenvector e₁.

Item 2, lower gap. E₂ − E₁ = s₂ − s₁ ≥ s₂ + ρ ≥ ρ by Lemma 5.1 and s₂ ≥ 0. Equality needs s₂ = 0, that is E₂ = −m, and then 0 = f(−m) = 2mρ² gives m = 0, so k = 0.

Item 2, upper gap, region I: |q|² ≥ (κ+3)mρ. By Lemma 5.3, s₃ ≥ ρ + 2m, and by Lemma 1, s₂ ≤ 2m. So E₃ − E₂ ≥ ρ. Equality needs s₂ = 2m, that is E₂ = m, and then 0 = f(m) = −2m|q|² gives m = 0 or q = 0. If q = 0 the condition of region I reads 0 ≥ (κ+3)mρ, so m = 0 again. Hence k = 0.

Item 2, upper gap, region II: |q|² < (κ+3)mρ. Then m > 0, and by Lemma 4, m(2μ − m)/μ² < (κ+3)mρ, so m > 2μ − (κ+3)μ²ρ. The condition ρ ≤ ρ₁ is equivalent to 2μ − (κ+3)μ²ρ ≥ c_κρ. So m > c_κρ. By Lemma 1, E₃ ≥ m and E₂ ≤ −m + ρ²/((κ−1)m), so

E₃ − E₂ ≥ h(m) = 2m − ρ²/((κ−1)m).

h is increasing in m and h(c_κρ) = ρ·(2c_κ − 1/((κ−1)c_κ)) = ρ, because c_κ is the positive root of 2c² − c − 1/(κ−1) = 0. So E₃ − E₂ > ρ in region II.

Item 3. E₂ is a simple eigenvalue for every k, so by (K3) it is real analytic on the torus, and so is V of Lemma 6. V vanishes only where q = 0 and E₂ = m. The zeros of q are k = 0 and the three points (π, 0), (0, π), (π, π). The last three have m ≥ 2μ > 0 and lie in region II, where the proof of item 2 gave E₂ ≤ −m + ρ²/((κ−1)m) with h(m) > ρ > 0, that is E₂ < m. So V has exactly one zero, at k = 0. Near k = 0 take the frame ψ = Pe₁/|Pe₁|; it is smooth because P is real analytic and P(0)e₁ = e₁ ≠ 0. Then V = ηψ with

η = ⟨ψ, V⟩ = ⟨Pe₁, V⟩/|Pe₁| = ⟨e₁, PV⟩/|Pe₁| = V₁/|Pe₁| = ρ·q̄/|Pe₁|.

The winding number of η around 0 is that of q̄ = sin k_x − i·sin k_y. On a small circle |q̄ − z̄| ≤ |k|³/6 < |z̄|, so q̄ is homotopic to z̄ through nonvanishing functions and its winding number is −1. By (K4), C = −1.

Item 4. H(ρ) − H(0) = ρ(e₂e₃† + e₃e₂†) has norm ρ. By (K2) every eigenvalue moves by at most ρ, so max_k E₃ and min_k E₁ move by at most ρ each. At ρ = 0 the spectrum is {ε₋, −m, ε₊} with ε₋ ≤ −m ≤ ε₊ (Lemma 3), so W₀ = max ε₊ − min ε₋. At k = (π, π): q = 0, m = 4μ, ε₊ = 4μ, ε₋ = −4κμ, so W₀ ≥ 4(κ+1)μ. ∎

Remarks. (1) ρ₁ is sufficient, not sharp: in the check of Section 7 the gap is still ρ at 3ρ₁ for (μ, κ) = (0.05, 1.05) and is smaller than ρ at 3ρ₁ in the other six cases. (2) Isolation alone holds on a larger range: for m > 0 and q ≠ 0, f(−m) > 0 > f(m) gives E₁ < −m < E₂ < m < E₃ for every ρ ≠ 0. (3) For μ = 0.3, κ = 4: c_κ = 0.729, ρ₁ = 0.4416. For μ = 1, κ = 2: c_κ = 1, ρ₁ = 1/3. (4) The referee asked for a global proof of the gap ρ(1 + O(ρ²)) and of C. Both are settled by items 2 and 3, with the gap exact.

## 4. Proposition 2: the flat band of Section 3b

H′(k) = H(k) + m(k)·1 has the same eigenvectors as H, so the same P, T, C and the same direct gaps; it still has only nearest neighbour hopping. Its eigenvalues are s_j = E_j + m.

**Proposition 2.** [PROVEN] Let 0 < ρ ≤ ρ₁. Then:

1. s₁ ≤ −ρ, 0 ≤ s₂ ≤ ρ, s₃ ≥ ρ for every k, and (s₁, s₂, s₃) = (−ρ, 0, ρ) at k = 0.
2. The width w(ρ) = max_k s₂ − min_k s₂ = max_k s₂ satisfies w(ρ) ≤ C_w·ρ², where C_w = sup_{k≠0} min(2m/|q|², 1/((κ−1)m)) (convention 2m/0 = +∞ [patch]) ≤ max(3μ/2, 4.2/((κ−1)μ)).
3. w(ρ)/ρ² → b* = sup_{k≠0} 2m/D₀ as ρ → 0, and μ ≤ b* ≤ C_w.
4. The indirect gaps are min_k s₂ − max_k s₁ = ρ and min_k s₃ − max_k s₂ = ρ − w(ρ). So the indirect gap of the middle band of H′ is exactly ρ − w(ρ) ≥ ρ(1 − C_wρ).

Proof. Item 1. s₁ ≤ −ρ is Lemma 5.1 and s₂ ≥ 0 is Lemma 1. For the rest, by Lemma 5.2 it is enough to show D₀ ≥ (κ−1)mρ for all k. If m ≤ 2μ, Lemma 4 gives D₀ ≥ m[(2μ − m)/μ² + 2(κ−1)m]; the bracket is affine in m with values 2/μ at m = 0 and 4(κ−1)μ at m = 2μ. If m > 2μ, D₀ ≥ 2(κ−1)m² ≥ 4(κ−1)μm. So D₀ ≥ m·min(2/μ, 4(κ−1)μ) always, and the claim holds when ρ ≤ min(2/((κ−1)μ), 4μ). Both are implied by ρ ≤ ρ₁: ρ₁ ≤ 2/((κ+3)μ) < 2/((κ−1)μ), and ρ₁ ≤ 2μ/c_κ < 4μ because c_κ > 1/2. The values at k = 0 are in Theorem 1.

Item 2. By Lemma 2 with E = E₂, s₂·N = ρ²(2m − s₂), so

s₂ = 2mρ²/(N + ρ²). (4.1)

With N ≥ |q|² (Lemma 6), s₂ ≤ 2mρ²/|q|² for q ≠ 0. By Lemma 1.3, s₂ ≤ ρ²/((κ−1)m) for m > 0. This gives w ≤ C_wρ². C_w is finite: for 0 < |k| ≤ 1, m ≤ μ|k|²/2 and |q|² ≥ 2|k|²/3 (bounds (B1), (B2) of Section 5.2; they are elementary inequalities for sin and cos and use nothing from this section), so 2m/|q|² ≤ 3μ/2; for k ∈ [−π, π]² with |k| ≥ 1 some coordinate has modulus at least 2^{−1/2}, so m ≥ μ(1 − cos 2^{−1/2}) ≥ 0.239μ and 1/((κ−1)m) ≤ 4.2/((κ−1)μ).

Item 3. b* ≤ C_w because D₀ ≥ |q|² and D₀ ≥ 2(κ−1)m². With E₂ = −m + s₂: N − D₀ = (2m − s₂)((κ−1)m + s₂) − 2(κ−1)m² = s₂((3−κ)m − s₂), so |N − D₀| ≤ C_wρ²·((κ+3)·4μ + C_wρ²) → 0 uniformly in k. Fix ε ∈ (0, 1]. On K_ε = {k ∈ [−π, π]² : |k| ≥ ε}, D₀ is bounded below by a positive constant, so by (4.1) s₂/ρ² → 2m/D₀ uniformly on K_ε. For 0 < |k| < ε, s₂/ρ² ≤ 2m/|q|² ≤ μ/(1 − ε²/3) by the same (B1), (B2). And b* ≥ lim inf_{k→0} 2m/D₀ = μ, because 2m ≥ μ|k|²(1 − |k|²/12) and D₀ ≤ |k|² + (κ−1)μ²|k|⁴/2. Hence lim sup w/ρ² ≤ max(b*, μ/(1 − ε²/3)) ≤ b*/(1 − ε²/3) for every ε, and lim inf w/ρ² ≥ sup_{K_ε} 2m/D₀ for every ε. Let ε → 0.

Item 4. By item 1, max s₁ = −ρ, min s₂ = 0 and min s₃ = ρ, all attained at k = 0, and max s₂ = w. ∎

Remark. For μ = 0.3, κ = 4 the supremum b* is attained at (π, 0) and (0, π): 2m/D₀ = 1/(2(κ−1)μ) = 0.5556 [NUMERICAL for the location of the maximum, the value at that point is exact]. This is the 0.555 of three_band.md, and the table there has indirect gap = ρ − width to all printed digits (0.1 − 0.0055 = 0.0945).

## 5. Theorem 3: the limit of T/ρ²

a = q̄/D₀, b = 2m/D₀, defined for k ≠ 0. Notation for this section: ∂ = ∂_z̄,

γ = (cos k_x + cos k_y)/2, χ = (cos k_x − cos k_y)/2, ∂m = μq/2, ∂q = χ, ∂q̄ = γ, ∂|q|² = q̄χ + qγ. (5.0)

Check: ∂_xm = μ·sin k_x, ∂_ym = μ·sin k_y; ∂_xq = cos k_x, ∂_yq = i·cos k_y, so ∂q = (cos k_x + i·i·cos k_y)/2; ∂_yq̄ = −i·cos k_y, so ∂q̄ = (cos k_x + cos k_y)/2.

**Theorem 3.** [PROVEN] For every μ > 0 and κ > 1 the integral I = ∫_{T²∖{0}}(|∂_z̄a|² + |∂_z̄b|²) d²k is finite, and

lim_{ρ→0} T(ρ)/ρ² = c(μ, κ) = (2/π)·I + μ²/6.

In particular c ≥ μ²/6 > 0.

The proof takes the rest of this section. By Theorem 1 and (1.1), T = (2/π)∫e_z̄ d²k for 0 < ρ ≤ ρ₁.

### 5.1 Far region

**Lemma 7.** [PROVEN, uses (K2), (K3)] Fix ε ∈ (0, 1] and K_ε = {k ∈ [−π, π]² : |k| ≥ ε}. Then

sup_{k∈K_ε} |e_z̄(k; ρ)/ρ² − (|∂a|² + |∂b|²)(k)| → 0 as ρ → 0.

Proof. Step 1, E₂ → −m in C¹(K_ε). H(k; ρ) is real analytic in (k, ρ) ∈ T² × R. Let k₀ ∈ K_ε. At (k₀, 0) the eigenvalue −m(k₀) is simple (Lemma 3). By (K3) there are a neighbourhood O of (k₀, 0) and a real analytic function Ẽ on O which is a simple eigenvalue of H(k; ρ) and equals −m(k₀) at (k₀, 0); shrinking O, Ẽ is the only eigenvalue within half the gap of −m(k₀). The ordered eigenvalue E₂(k; ρ) is continuous by (K2) and equals −m(k₀) at (k₀, 0), so E₂ = Ẽ on a smaller neighbourhood. Hence E₂ is C^∞ on an open set containing K_ε × {0}. K_ε is compact, so this open set contains K_ε × [−ρ′, ρ′] for some ρ′ > 0, and E₂ and its first k derivatives are uniformly continuous there. So E₂(·; ρ) → E₂(·; 0) = −m in C¹(K_ε).

Step 2. N = |q|² + (m − E₂)(E₂ + κm) → |q|² + 2m·(κ−1)m = D₀ in C¹(K_ε), and D₀ ≥ δ_ε > 0 on K_ε. So for small ρ, N ≥ δ_ε/2 on K_ε, and A = q̄/N, B = (m − E₂)/N converge to a and 2m/D₀ = b in C¹(K_ε).

Step 3. By Lemma 6, u = V/N = (ρA, 1, ρB) is a nonvanishing eigenvector on K_ε. By (1.2), with the pairs (2,1), (2,3), (1,3):

e_z̄ = ρ²·[|∂A|² + |∂B|² + ρ²|A∂B − B∂A|²] / (1 + ρ²(|A|² + |B|²))².

A, B, ∂A, ∂B are bounded on K_ε uniformly in small ρ and converge uniformly, so e_z̄/ρ² → |∂a|² + |∂b|² uniformly on K_ε. ∎

### 5.2 Near region: the uniform neck estimate

Write λ = |k| and X = λ²/ρ². The core profile is

e_core(k; ρ) = μ²ρ⁶λ⁴/(ρ² + λ²)⁵ = M₀²/(1 + X), M₀ = μρ²λ²/(ρ² + λ²)² ≤ μ/4.

**Lemma 8 (uniform estimate on a fixed disc).** [PROVEN] Let c₁ = (κ+1)μ², c₆ = 1/3 + 2c₁, c₇ = c₆ + 3μ²/2 and ε₀ = min(1, (2c₇)^{−1/2}). There is C₀ depending only on μ and κ (given at the end of the proof) such that for all 0 < ρ ≤ ρ₁ and all k with 0 < |k| ≤ ε₀:

|e_z̄(k; ρ) − e_core(k; ρ)| ≤ C₀·ρ².

The estimate holds in the core (λ ≤ Rρ), in the neck (Rρ ≤ λ ≤ δ) and up to the fixed radius ε₀ with the same constant.

Proof. Throughout 0 < λ ≤ ε₀ ≤ 1. Note c₇ ≥ 2c₁, so c₁ε₀² ≤ 1/4 and c₇ε₀² ≤ 1/2.

Step 0, elementary bounds for λ ≤ 1.

(B1) (μλ²/2)(1 − λ²/12) ≤ m ≤ μλ²/2. Reason: x²/2 − x⁴/24 ≤ 1 − cos x ≤ x²/2, and k_x⁴ + k_y⁴ ≤ λ⁴.

(B2) λ²(1 − λ²/3) ≤ |q|² ≤ λ²; in particular |q|² ≥ 2λ²/3. Reason: sin²x = (1 − cos 2x)/2 ∈ [x² − x⁴/3, x²].

(B3) 1 − λ²/4 ≤ γ ≤ 1 and |χ| ≤ λ²/4. Reason: γ = 1 − (1 − cos k_x)/2 − (1 − cos k_y)/2, and |cos k_x − cos k_y| = |(1 − cos k_y) − (1 − cos k_x)| ≤ max(k_x², k_y²)/2.

(B4) |∂|q|²| ≤ |q|(|χ| + γ) ≤ 5λ/4.

Step 1, the scalar unknown. In the near region q ≠ 0 and m > 0, so N > 0 (Lemma 6). Put y = N + ρ² and t = ρ²/y ∈ (0, 1). By (4.1), E₂ + m = 2mt, so m − E₂ = 2m(1 − t) and E₂ + κm = m(κ − 1 + 2t), and the definition of N becomes

y = ρ² + |q|² + 2m²Φ(t), Φ(t) = (1 − t)(κ − 1 + 2t). (5.1)

On [0, 1]: 0 ≤ Φ ≤ κ + 1, and Φ′(t) = 3 − κ − 4t lies in [−1−κ, 3−κ], so |Φ′| ≤ κ + 1 (κ > 1). Consequently

(B5) ρ² + |q|² ≤ y ≤ ρ² + |q|² + 2(κ+1)m², and with (B1), (B2): (ρ² + λ²)(1 − λ²/3) ≤ y ≤ (ρ² + λ²)(1 + c₁λ²/2).

Step 2, the derivative of y. y is real analytic (E₂ is) and (5.1) holds identically, so it can be differentiated. With ∂t = −(t/y)∂y and (5.0):

∂y = ∂|q|² + 2μmΦq − θ·∂y, θ = 2m²Φ′(t)·t/y.

|θ| ≤ 2(κ+1)m²/|q|² ≤ 2(κ+1)(μ²λ⁴/4)/(2λ²/3) = (3/4)c₁λ² ≤ 3/16. So ∂y − ∂|q|² = (2μmΦq − θ∂|q|²)/(1 + θ), and with |2μmΦq| ≤ 2μ(μλ²/2)(κ+1)λ = c₁λ³, (B4) and 1/(1 + θ) ≤ 2:

(B6) |∂y − ∂|q|²| ≤ 2(c₁λ³ + (3/4)c₁λ²·(5/4)λ) ≤ 4c₁λ³.

Step 3, the chart. U = V/(ρq̄) = (1, U₂, U₃) with U₂ = N/(ρq̄), U₃ = (m − E₂)/q̄ = 2m(1 − t)/q̄. By (1.2),

e_z̄ = 𝒩/Δ², 𝒩 = |∂U₂|² + |∂U₃|² + |U₂∂U₃ − U₃∂U₂|², Δ = 1 + |U₂|² + |U₃|². (5.2)

Derivative of U₂. ∂N = ∂y, so ∂U₂ = (q̄∂y − Nγ)/(ρq̄²). Now q̄∂|q|² = q̄²χ + |q|²γ and N = |q|² + 2m²Φ, hence

∂U₂ = χ/ρ + (∂y − ∂|q|²)/(ρq̄) − 2m²Φγ/(ρq̄²).

With (B3), (B6), (B2), (B1): |∂U₂| ≤ (1/ρ)[λ²/4 + 4c₁λ³/((2/3)^{1/2}λ) + 2(κ+1)(μ²λ⁴/4)/(2λ²/3)] = (λ²/ρ)[1/4 + 4(3/2)^{1/2}c₁ + (3/4)c₁], so

(B7) |∂U₂| ≤ c₂λ²/ρ, c₂ = 1/4 + 6c₁.

Derivative of U₃. ∂(2m/q̄) = μq/q̄ − 2mγ/q̄² = (μ|q|² − 2mγ)/q̄², and −(2m/q̄)∂t = (2mt/(q̄y))∂y. So

∂U₃ = M + r₃, M = 2mtγq/(q̄y), r₃ = (1 − t)(μ|q|² − 2mγ)/q̄² + (2mt/y)(χ + (∂y − ∂|q|²)/q̄).

Here the two leading terms μ|q|² and 2mγ cancel: μ|q|² ∈ [μλ² − μλ⁴/3, μλ²] by (B2), and 2mγ ∈ [μλ²(1 − λ²/12)(1 − λ²/4), μλ²] ⊂ [μλ² − μλ⁴/3, μλ²] by (B1), (B3). So |μ|q|² − 2mγ| ≤ μλ⁴/3 and the first term of r₃ is at most (μλ⁴/3)/(2λ²/3) = μλ²/2. For the second, 2m/y ≤ μλ²/|q|² ≤ 3μ/2 and |χ| + |∂y − ∂|q|²|/|q| ≤ (1/4 + 5c₁)λ². So

(B8) |r₃| ≤ c₃λ², c₃ = μ/2 + (3μ/2)(1/4 + 5c₁).

Step 4, comparison with the model quantities.

Size of M. |M| = 2mγρ²/y², so |M|/M₀ = (2m/(μλ²))·γ·((ρ² + λ²)/y)². By (B1), (B3), (B5) the three factors lie in [1 − λ²/12, 1], [1 − λ²/4, 1] and [(1 + c₁λ²/2)^{−2}, (1 − λ²/3)^{−2}]. Upper bound: (1 − λ²/3)^{−2} ≤ 1 + 2λ² (for u = λ²/3 ≤ 1/3, (1 − u)^{−2} = 1 + u(2 − u)/(1 − u)² ≤ 1 + 4.5u). Lower bound: (1 − λ²/3)(1 − c₁λ²) ≥ 1 − (1/3 + c₁)λ². So

(B9) ||M| − M₀| ≤ c₄λ²M₀, c₄ = 2 + c₁; |M| ≤ c₅ = (1 + c₄)μ/4; ||M|² − M₀²| ≤ c₄(2 + c₄)λ²M₀² ≤ c₄(2 + c₄)(μ²/16)λ².

Size of U₂. |U₂| = (|q|/ρ)(N/|q|²) and 1 ≤ N/|q|² ≤ 1 + 2(κ+1)m²/|q|² ≤ 1 + (3/4)c₁λ² ≤ 19/16. So |U₂| ≤ (5/4)X^{1/2}, |U₂|² ≥ |q|²/ρ² ≥ X(1 − λ²/3), and |U₂|² ≤ X(1 + (3/4)c₁λ²)² ≤ X(1 + 2c₁λ²). Hence

(B10) ||U₂|² − X| ≤ c₆λ²X.

Size of U₃. |U₃| ≤ 2m/|q| ≤ μλ²/((2/3)^{1/2}λ), so |U₃| ≤ (5/4)μλ and |U₃|² ≤ (3/2)μ²λ².

Denominator. |Δ − (1 + X)| ≤ c₆λ²X + (3/2)μ²λ² ≤ c₇λ²(1 + X) ≤ (1 + X)/2. So (1 + X)/2 ≤ Δ ≤ 3(1 + X)/2 and

(B11) |Δ^{−2} − (1 + X)^{−2}| = |1 + X − Δ|·(1 + X + Δ)/(Δ²(1 + X)²) ≤ c₇λ²(1 + X)·(5/2)(1 + X)·4/(1 + X)⁴ = 10c₇λ²/(1 + X)².

Step 5, the numerator. Let 𝒩₀ = M₀²(1 + X), so that e_core = 𝒩₀/(1 + X)². Use λ² = ρ²X and λ ≤ 1.

(a) |∂U₂|² ≤ c₂²λ⁴/ρ² = c₂²ρ²X².

(b) ||∂U₃|² − M₀²| ≤ 2|M||r₃| + |r₃|² + ||M|² − M₀²| ≤ c₈λ² = c₈ρ²X, c₈ = 2c₅c₃ + c₃² + c₄(2 + c₄)μ²/16.

(c) U₂∂U₃ − U₃∂U₂ = U₂M + r₄ with r₄ = U₂r₃ − U₃∂U₂, |r₄| ≤ (5/4)X^{1/2}c₃λ² + (5/4)μλ·c₂λ²/ρ = c₉X^{1/2}λ², c₉ = (5/4)(c₃ + μc₂) (λ/ρ = X^{1/2}). Then ||U₂M + r₄|² − |U₂|²|M|²| ≤ 2|U₂||M||r₄| + |r₄|² ≤ ((5/2)c₅c₉ + c₉²)Xλ², and ||U₂|²|M|² − XM₀²| ≤ c₆λ²X·c₅² + X·c₄(2 + c₄)(μ²/16)λ². So

||U₂∂U₃ − U₃∂U₂|² − XM₀²| ≤ c₁₀Xλ² = c₁₀ρ²X², c₁₀ = (5/2)c₅c₉ + c₉² + c₆c₅² + c₄(2 + c₄)μ²/16.

Since X ≤ (1 + X)² and X² ≤ (1 + X)²: |𝒩 − 𝒩₀| ≤ c₁₁ρ²(1 + X)², c₁₁ = c₂² + c₈ + c₁₀.

Step 6, conclusion. By (5.2), Δ ≥ (1 + X)/2 and (B11):

|e_z̄ − e_core| ≤ |𝒩 − 𝒩₀|/Δ² + 𝒩₀·|Δ^{−2} − (1 + X)^{−2}| ≤ 4c₁₁ρ² + 10c₇λ²M₀²/(1 + X) ≤ 4c₁₁ρ² + 10c₇ρ²·(X/(1 + X))·μ²/16.

So the lemma holds with C₀ = 4c₁₁ + (5/8)c₇μ². ∎

Remarks. (1) Where the μ²/6 comes from: the only term of the numerator that is not O(ρ²(1 + X)²) is M, the derivative of the factor 1 − t = N/(N + ρ²) in the third component. The derivative of 2m/q̄ itself is O(λ²), by the cancellation in (B8). (2) The constant C₀ is crude (above 35 for μ = 0.3, κ = 4, where the measured supremum of |e_z̄ − e_core|/ρ² is 0.018). Only its independence of ρ matters.

### 5.3 Proof of Theorem 3

Let J(ρ) = ∫_{[−π,π]²} e_z̄ d²k = (π/2)T(ρ) for 0 < ρ ≤ ρ₁, and for ε ∈ (0, ε₀] let I(ε) = ∫_{K_ε}(|∂a|² + |∂b|²) d²k, which is finite because the integrand is continuous on the compact set K_ε. Split the square into the disc 𝔻_ε = {|k| < ε} and K_ε.

Disc. By Lemma 8, |∫_{𝔻_ε}(e_z̄ − e_core) d²k| ≤ C₀ρ²·πε². With d²k = π·d(λ²) = πρ²·dX after the angular integration,

∫_{𝔻_ε} e_core d²k = μ²·πρ²·∫₀^{ε²/ρ²} X²/(1 + X)⁵ dX, so (1/ρ²)∫_{𝔻_ε} e_core d²k → πμ²/12 as ρ → 0, by (K6).

Complement. By Lemma 7, (1/ρ²)∫_{K_ε} e_z̄ d²k → I(ε).

Together: for every ε ∈ (0, ε₀],

lim sup_{ρ→0} |J(ρ)/ρ² − I(ε) − πμ²/12| ≤ πC₀ε². (5.3)

With ε = ε₀, (5.3) shows L = lim sup J/ρ² < ∞. Then (5.3) for general ε gives I(ε) ≤ L − πμ²/12 + πC₀ε₀² for all ε ≤ ε₀. The integrand of I is nonnegative and K_ε increases to [−π, π]² ∖ {0} as ε ↓ 0, so by monotone convergence I(ε) ↑ I and I < ∞. Finally (5.3) gives lim sup |J/ρ² − I − πμ²/12| ≤ πC₀ε² + (I − I(ε)) for every ε, and the right side tends to 0. So J/ρ² → I + πμ²/12 and T/ρ² = (2/π)J/ρ² → (2/π)I + μ²/6. ∎

Remark. The proof does not need a bound for |∂a|² + |∂b|² near k = 0. Integrability at 0 comes out of (5.3).

## 6. Consequences

**Corollary 4 (the upper bound T ≤ C₁(D/W)² for all small D/W).** [PROVEN] Fix μ > 0, κ > 1.

1. T/r² → c(μ, κ)·W₀² as ρ → 0.
2. There are r₀ > 0 and C₁ < ∞ such that for every r ∈ (0, r₀] there is ρ ∈ (0, ρ₁] for which the middle band of H is isolated, has |C| = 1, D/W = r exactly, and T ≤ C₁·r².

Proof. Item 1: r = ρ/W(ρ) and W(ρ) → W₀ > 0 by Theorem 1.4, so T/r² = (T/ρ²)·W(ρ)² → c·W₀². Item 2: by (K2) each E_j(k; ρ) is Lipschitz in ρ with constant 1, uniformly in k, so W(ρ) is continuous in ρ, and W(ρ) > 0. So ρ ↦ ρ/W(ρ) is continuous on (0, ρ₁] and tends to 0 as ρ → 0. By Theorem 3 choose ρ₂ ∈ (0, ρ₁] with T ≤ 2cρ² for ρ ≤ ρ₂, and put r₀ = ρ₂/W(ρ₂). By the intermediate value theorem every r ∈ (0, r₀] equals ρ/W(ρ) for some ρ ∈ (0, ρ₂]. For that ρ, T ≤ 2cρ² = 2c·W(ρ)²·r² ≤ 2c(W₀ + 2ρ₁)²·r². ∎

Values [NUMERICAL evaluation of the proven constant]: c(0.3, 4) = 0.4511653, W₀ = 6.01335, c·W₀² = 16.314. c(1, 2) = 0.7267256, W₀ = 12, c·W₀² = 104.65. The first is the 16.3 of three_band.md.

**Lemma 9 (the bubble sits at the gap scale).** [PROVEN, uses (K2), (K5)] For fixed μ, κ there is ρ₃ ∈ (0, min(ρ₁, π/2)] [patch] such that for 0 < ρ ≤ ρ₃: ∫_{|k|<2ρ} tr g d²k ≥ π. Consequently the concentration function of Section 4 of proof_nband.md satisfies Q(K·r) ≥ π with K = max(1, 2(W₀ + 2ρ₁)).

Proof. For x ∈ R², |x| ≤ 3, let H̃_ρ(x) = H(ρx)/ρ and ξ = x₁ + i·x₂. Its entries are m(ρx)/ρ, q(ρx)/ρ and 1. Since |m(ρx)/ρ| ≤ μρ|x|²/2, |∂_{x_i}(m(ρx)/ρ)| = μ|sin ρx_i| ≤ μρ|x|, |sin(ρx_i)/ρ − x_i| ≤ ρ²|x|³/6 and |cos ρx_i − 1| ≤ ρ²|x|²/2, H̃_ρ → L in C¹ on |x| ≤ 3, where L(x) = [[0, 0, −ξ̄], [0, 0, 1], [−ξ, 1, 0]]. L(x) has eigenvalues 0 and ±(1 + |ξ|²)^{1/2} (Lemma 2 with m = 0, ρ = 1) and the eigenvector (1, ξ, 0) for 0. For ρ small, ‖H̃_ρ − L‖ ≤ 1/4 on |x| ≤ 3, so by (K2) exactly one eigenvalue of H̃_ρ(x) lies inside the circle |ζ| = 1/2, at distance at least 1/4 from it, and the others outside at distance at least 1/4. This eigenvalue is E₂(ρx)/ρ and its projector is P(ρx). By (K5), P(ρx) = (1/2πi)∮(ζ − H̃_ρ(x))^{−1}dζ with resolvent norm at most 4 on the circle, and ∂_x(ζ − H̃)^{−1} = (ζ − H̃)^{−1}(∂_xH̃)(ζ − H̃)^{−1}, so P(ρx) → P_L(x) in C¹ on |x| ≤ 3. tr g·d²k is invariant under k = ρx ((N4) of proof_nband.md), so

∫_{|k|<2ρ} tr g d²k → ∫_{|x|<2} tr g(P_L) d²x = ∫_{|x|<2} 2/(1 + |x|²)² d²x = 2π·4/5 = 8π/5 > π.

The density: for u = (1, ξ, 0), (1.2) gives e_z̄ = 0 and e_z = 1/(1 + |ξ|²)², so tr g = 2/(1 + |ξ|²)². For the last claim, 2ρ = 2W(ρ)·r ≤ K·r and Q is nondecreasing in the radius. ∎

**Corollary 5 (statement (c): the exponent 2 for interior bands).** For r ∈ (0, 1] let T₃(r) be the infimum of T over all isolated bands with |C| = 1 and D/W = r of three band models with all orbitals at the same position and nearest neighbour hopping, and T₃^{gap}(r; K) the same infimum over the bands that also satisfy Q(K·r) ≥ π.

1. [PROVEN, Corollary 4 and Lemma 9] T₃(r) ≤ T₃^{gap}(r; K) ≤ C₁·r² for all r ≤ r₀ (r₀ reduced so that ρ ≤ ρ₃: apply the intermediate value argument of Corollary 4 on [0, min(ρ₂, ρ₃)] [patch]), with K = max(1, 2(W₀ + 2ρ₁)) and (μ, κ) any fixed admissible pair. The bands that realise this are middle bands.
2. [CITED: Corollary A1 of proof_nband.md with N = 3, d = 1] T₃(r) ≥ 2c₀·r²/log(πe/r²) with an absolute constant c₀ > 0.
3. [CITED: Theorem C of proof_nband.md] T₃^{gap}(r; K) ≥ c(3, 1, K)·r² for every K ≥ 1 (for K < 2^{1/2} the class is empty and the infimum is +∞).
4. [CITED: Theorem D and Corollary D3 of proof_nband.md; patched after the agy referee read] An extremal band with Q(K·r) ≥ π has T > δ(1/(2K), 3, 1) > 0. So for small r no band in the gap scale class with T ≤ C₁r² is extremal, and for N = 3 the only interior band is the middle one. Corollary D2 (T·log(1/r)/r² → ∞ for extremal bands) does not by itself exclude an extremal band with T ≤ C₁r² outside the gap scale class; that needs the logarithm free statement (proof_rigidity.md, Corollary R3, not yet refereed).
5. [CITED: Theorem U of proof_unconditional.md and the paragraph "Physical reading" in its Section 5b] For two bands of range d, H = h₀·1 + h·σ: lim inf T/r_h ≥ 2/(πd²) as r_h → 0, where r_h = min|h|/max|h|; and D/W ≤ r_h. [patch] If D/W → 0 along a sequence: on a subsequence either r_h → 0, and then T ≥ (2/(πd²) − o(1))·r_h ≥ (2/(πd²) − o(1))·D/W, or r_h ≥ c > 0, and then T is bounded below by a positive constant (the patch in Corollary U1 there) and T/(D/W) → ∞. So T ≥ (2/(πd²) − o(1))·D/W as D/W → 0. The matching upper bound T ≤ C·D/W for two bands, realised for every small D/W, is Theorem 3 of proof.md (h₀ = 0, D/W = r_h, r continuous in ρ). I read the statements, not the proofs.

Conclusion. For three orbitals, log T₃(r)/log r → 2 as r → 0: the exponent 2 is exact. More precisely c′·r²/log(1/r) ≤ T₃(r) ≤ C₁·r², and in the gap scale class c·r² ≤ T₃^{gap}(r; K) ≤ C₁·r² with no logarithm, for K ≥ max(1, 2(W₀ + 2ρ₁)) and 0 < r ≤ r₀. For two bands the corresponding exponent is 1 (lower bound from Theorem U, upper bound from proof.md Theorem 3).

What this rests on. Item 1 rests only on this file. Items 2 to 5 are quoted from proof_nband.md and proof_unconditional.md with their own status: proved there, refereed once by a second model, not read by an outside expert; Theorem C uses Lemma B of that file by reference, which its author lists as its least checked step. If Theorem C fell, the logarithm free lower bound of item 3 would be lost, items 1, 2, 4 and the exponent statement would stay. For the family itself no cited result is needed: T/ρ² → c > 0 is a two sided statement.

## 7. Numerical checks

None of this is part of a proof. Script: `three_band_proof_check.py`, CPU only. Run times on this machine: algebra 0.5 s, gap 15 s, chern 3 s, near 7 s, far 0.4 s, limit 15 s, conc 1 s, bounds 2 s. The excess density is computed from first order perturbation theory, Q∂ψ = Σ_{n≠2} ψ_n⟨ψ_n|∂H|ψ₂⟩/(E₂ − E_n), with `eigh`. This does not use the closed form of Lemma 6 or the chart of Lemma 8. Torus integrals use four triangles k = r(1, s) (and rotations) with r = ρ·sinh(u) and Gauss Legendre nodes in u and s, so the grid is graded at the scale ρ around k = 0. Node doubling was done for check F only: there c and every T/ρ² agree to ten digits when the number of panels is doubled in both variables. Checks C and H use Gauss Legendre rules of the same kind without doubling.

A. Exact algebra [NUMERICAL, mode `algebra`]. 20000 random points, μ ∈ (0.1, 2), κ ∈ (1.05, 8), ρ ∈ (0.001, 1)·ρ₁, a third of the k at the scale ρ around 0.

| item | result |
|---|---|
| Lemma 1.1, worst violation of E₁ ≤ −m ≤ E₂ ≤ m ≤ E₃ | none (largest value of a left side minus a right side: −1e-9) |
| Lemma 2, relative residual of (E + m)N_E = ρ²(m − E), three roots | 2e-15 |
| Lemma 6, relative residual of (H − E₂)V = 0; smallest N/\|q\|² − 1 | 1e-14; +1e-8 |
| Lemma 3, g₊g₋ = D₀ | 3e-15 |
| Lemma 5, the three formulas for F(−ρ), F(ρ), F(ρ + 2m) against the determinant | 1e-15 each |
| Lemma 4, smallest value of \|q\|² − m(2μ − m)/μ² | −2e-16 (rounding) |
| (4.1) and (5.1) | 6e-12; 1e-14 |
| e_z̄ from the chart (5.2) with implicit differentiation, against perturbation theory | median 8e-15, worst 5e-9 (relative) |
| Lemma 1.3 | holds up to rounding (largest excess 5e-15) |

A sign error in (2.1), (2.2), in Lemma 5 or in the chart derivatives of Lemma 8 would show here.

B. Theorem 1 and Proposition 2 [NUMERICAL, mode `gap`]. Grid 720 × 720, which contains k = 0 and the three other zeros of q exactly. Seven cases (μ, κ) = (0.3, 4), (1, 2), (0.05, 1.05), (3, 1.2), (0.5, 2.9), (2, 8), (0.15, 30), each at ρ/ρ₁ = 1, 0.3, 0.03. In all 21 rows: D/ρ − 1 = 0 to machine precision with the minimum at k = 0 and the second smallest gap on the grid strictly larger; min s₃ = ρ and max s₁ = −ρ; indirect gap minus (ρ − width) = 0 to machine precision. width/ρ² approaches sup 2m/D₀ from below, for example 0.52562, 0.55258, 0.55553 against 0.55556 for (0.3, 4). At ρ = 3ρ₁, outside the theorem, D < ρ in six of the seven cases (D/ρ between 0.38 and 0.88) and min s₃ < ρ in three; so the hypothesis ρ ≤ ρ₁ is not empty, and ρ₁ is within a factor 3 of the truth in those cases.

C. Orientation and Chern number [NUMERICAL, mode `chern`]. For (μ, κ, ρ) = (0.3, 4, 0.2), (1, 2, 0.15), (0.5, 1.3, 0.1): the plaquette sum of three_band.py gives +1.0000; (1/π)∫(e_z̄ − e_z) = −1.000000, which is C in (N2); the winding number of q̄ on a small circle is −1; and (2/π)∫e_z̄ equals (1/2π)∫tr g − 1 to seven digits (for example 1.749355e-2 both ways). An error in (S3) would show as a wrong sign or as T off by 2.

D. Lemma 8 [NUMERICAL, mode `near`]. Supremum of |e_z̄ − e_core|/ρ² over polar grids in 0 < |k| ≤ ε₀ (radii log spaced from 10⁻³ρ, 96 angles).

| μ, κ, ε₀ | ρ = 0.1 | 0.03 | 0.01 | 0.003 | 0.001 | 0.0003 |
|---|---|---|---|---|---|---|
| 0.3, 4, 1.0 | 0.0174 | 0.0179 | 0.0181 | 0.0182 | 0.0182 | 0.0182 |
| 1, 2, 1.0 | 0.1619 | 0.2194 | 0.2394 | 0.2468 | 0.2489 | 0.2497 |
| 2, 1.2, 1.0 | 0.3937 | 0.4104 | 0.4120 | 0.4121 | 0.4122 | 0.4155 |

Bounded as ρ → 0, as the lemma says. A wrong core profile (a wrong power, or a wrong factor in M) would make this supremum grow like 1/ρ². The same numbers come out with ε₀ = 0.3 in the small ρ columns, so the supremum sits in the neck and core, not at the outer edge.

E. Lemma 7 [NUMERICAL, mode `far`]. e_z̄/ρ² at six fixed k for ρ = 10⁻¹ to 10⁻⁴ against |∂a|² + |∂b|². Example (μ, κ) = (0.3, 4), k = (0.4, 0.2): 0.01624826, 0.01663755, 0.01665123, 0.01665136, limit 0.01665136. At k = (π, 0) both are 0; at (π, π): 0.01339592 both.

F. Theorem 3 [NUMERICAL, mode `limit`]. c from the same quadrature: c(0.3, 4) = 0.4511652660, c(1, 2) = 0.7267255906.

| ρ | T/ρ², μ = 0.3, κ = 4 | c − T/ρ² | T/ρ², μ = 1, κ = 2 | c − T/ρ² |
|---|---|---|---|---|
| 0.2 | 0.4373387 | 1.4e-2 | 0.5776281 | 1.5e-1 |
| 0.1 | 0.4470104 | 4.2e-3 | 0.6660812 | 6.1e-2 |
| 0.05 | 0.4499675 | 1.2e-3 | 0.7052457 | 2.1e-2 |
| 0.035 | 0.4505393 | 6.3e-4 | 0.7145762 | 1.2e-2 |
| 0.01 | 0.4511031 | 6.2e-5 | 0.7252649 | 1.5e-3 |
| 0.002 | 0.4511622 | 3.1e-6 | 0.7266430 | 8.3e-5 |
| 0.001 | 0.4511644 | 8.2e-7 | 0.7267023 | 2.3e-5 |

So T/ρ² reaches c to six digits. An error in the constant μ²/6 (0.015 and 0.167 in the two cases) or in the far field integrand would be visible at the 10⁻² level. The rate is not ρ²: a fit of (c − T/ρ²)/ρ² = A·log(1/ρ) + B on ρ = 0.01, 0.005, 0.002, 0.001, 0.0005 (printed by the same mode) gives A = 0.0880, B = 0.2164 for (0.3, 4) and A = 3.7499, B = −2.6623 for (1, 2), with largest residuals 1.3e-5 and 1.8e-4. I state no formula for A. Comparison with three_band.md: its values at ρ = 0.1 and 0.07 agree with these (0.4470, 0.4490); its values at ρ = 0.05 and 0.035 (0.4499, 0.4501) are low by 1e-4 and 4e-4, a grid effect of the plaquette method, and its 0.714 for (1, 2) at ρ = 0.035 agrees with 0.7146.

G. The intermediate inequalities of Lemma 8 [NUMERICAL, mode `bounds`]. 400000 random points: μ ∈ (0.05, 3), κ − 1 ∈ (0.01, 16), ρ/ρ₁ ∈ (10⁻³, 1), 2·10⁻³ ≤ |k| ≤ ε₀(μ, κ). For each inequality the largest ratio of the left side to the right side, with the constants c₁ to c₁₁ and C₀ exactly as in the proof (the proof needs at most 1):

| inequality | largest ratio |
|---|---|
| (B5) upper, lower | 1.0000, 1.0000 |
| (B6) | 0.222 |
| (B7) | 0.883 |
| (B8) | 0.148 |
| (B9), first inequality | 0.874 |
| (B10) | 0.967 |
| \|U₃\| ≤ (5/4)μλ | 0.874 |
| \|Δ − (1 + X)\| ≤ c₇λ²(1 + X) | 0.952 |
| step 5 (b) | 0.013 |
| step 5 (c) | 0.011 |
| \|𝒩 − 𝒩₀\| ≤ c₁₁ρ²(1 + X)² | 0.608 |
| Lemma 8, e_z̄ from the chart and from perturbation theory | 0.251, 0.251 |

So none of the eleven constants is too small on this sample, and several elementary bounds are nearly attained. A first run that included |k| down to 10⁻⁸ showed ratios far above 1; at those points 1 − cos k rounds to 0 in double precision, so that run tested rounding and not the lemma. The range above keeps |k|² at least 10¹⁰ times the rounding unit. Below |k| = 2·10⁻³ the intermediate inequalities are untested; the final inequality is covered there by check D, which goes down to |k| = 3·10⁻⁷.

H. Lemma 9 [NUMERICAL, mode `conc`]. ∫_{|k|<2ρ} tr g d²k = 5.03168, 5.02773, 5.02665, 5.02656, 5.02655 for ρ = 0.2, 0.1, 0.03, 0.01, 0.001 at (0.3, 4); limit 8π/5 = 5.02655.

## 8. Dependency list

1. Theorem 1: Lemmas 1, 2, 4, 5, 6; cited (K1), (K2), (K3), (K4). No numerical input.
2. Proposition 2: Lemmas 1, 2, 4, 5, 6 and the bounds (B1), (B2).
3. Theorem 3: Theorem 1 (for (1.1) and isolation), Lemma 3, Lemma 6, Lemma 7 (cited (K2), (K3)), Lemma 8 (which uses Lemma 1, Lemma 6 and the identity (4.1), itself a consequence of Lemma 2), cited (K6).
4. Corollary 4: Theorems 1 and 3, (K2).
5. Lemma 9: Lemma 2, (K2), (K5), (N4) of proof_nband.md.
6. Corollary 5: Corollary 4 and Lemma 9 from this file; Corollary A1, Theorems C and D of proof_nband.md and Theorem U of proof_unconditional.md as cited results.
7. Nothing in items 1 to 5 depends on a numerical result, on proof_nband.md beyond the conventions (N2), (N4) and the three line fact (F6), or on a conjecture.

## 9. Where an error would most likely be

In decreasing order of my own doubt.

1. Lemma 8, the bookkeeping. Eleven constants and four nested comparisons. The two places that decide the value of the limit are the cancellation μ|q|² − 2mγ = O(λ⁴) in (B8) and the identification of M with M₀ in (B9). If either were wrong the constant μ²/6 would change. Checks D and F test exactly this: the supremum in D stays bounded down to ρ = 0.0003, and T/ρ² meets c to six digits. An arithmetic slip in one of the constants c₂ to c₁₁ would change C₀ and nothing else; check G tests each of them on random points and finds no violation for |k| ≥ 2·10⁻³.
2. The order of limits in Section 5.3, and Lemma 7 at the three points where q = 0 and m > 0. There N at ρ = 0 is D₀ = 2(κ−1)m² > 0 only because κ > 1; the chart u = V/N is used on K_ε, the chart V/(ρq̄) only on the punctured disc. Check E includes (π, 0) and (π, π).
3. Orientation: that the excess is e_z̄ and that C = −1 in (N2). The proof goes through (F6) of proof_nband.md, whose sign I rederived in (K4). Check C confirms it three ways. If the sign were the other one, T would be (2/π)∫e_z, which is larger by 2, so the error could not hide.
4. Theorem 1, upper gap: the split into regions I and II and the implication from Lemma 4. The point to check is that region II really forces m > c_κρ, including m > 2μ where Lemma 4 is vacuous (there the claim is trivial because 2μ > 2μ − (κ+3)μ²ρ ≥ c_κρ). Check B includes κ close to 1, κ < 3, large μ and large κ.
5. Lemma 5: the three closed forms of F and the rules (R1), (R2). The closed forms are tested against the determinant in check A. The rules are stated for coinciding roots as well.
6. Theorem 1, item 3: the frame Pe₁/|Pe₁| is used only near k = 0; the claim that V has no other zero uses the upper gap proof at the three other zeros of q.
7. Corollary 5 relies on results I did not recheck: Corollary A1, Theorems C and D of proof_nband.md and Theorem U of proof_unconditional.md. I read the statements and the proofs of A1, C, D once for this file and did not read proof_unconditional.md beyond the statement of Theorem U, its scope paragraph and the relation D/W ≤ min|h|/max|h|.
8. The quadrature of check F. The far integrand is bounded but not continuous at k = 0; the triangle coordinates remove this, and doubling the panels changes c in the eleventh digit. I did not run three_band_coeff.py (a Cartesian midpoint grid); the values quoted from it in three_band.md, 0.4512 and 0.7267, agree with mine to the four digits given.

## 10. What remains open

1. The rate in Theorem 3. Numerically c − T/ρ² = ρ²(A·log(1/ρ) + B) + smaller [NUMERICAL], with A = 0.0880 for (0.3, 4) and A = 3.7499 for (1, 2). Expected source [CONJECTURE, not derived]: in the neck the next terms of the density are of relative size ρ²/|k|² (the normalisation 1/(1 + ρ²|a|²)² and the cross term between ∂b and the core correction of the third component), and ∫ρ²/|k|² d²k over ρ < |k| < 1 gives the logarithm. A formula for A was not attempted. Lemma 8 gives no rate because its error C₀ρ² is compared with a far field density of the same order.
2. An explicit bound T ≤ C₁ρ² for every ρ ≤ ρ₁ with a computed C₁. Theorem 3 gives it for small ρ; for all ρ ≤ ρ₁ it follows from continuity without a number. Lemma 8 would give a number on the disc; the far region needs a quantitative Lemma 7, which was not written.
3. The best constant. Within the family, c·W₀² was scanned in two parameters in three_band_coeff.py (minimum 16.3). Outside the family three_band.md reports 6.87 at one value of r from a free optimisation. The conjectured lower bound 2/π of proof_nband.md is far below both.
4. The lower bound T ≥ c·r² without logarithm for all bands (statement (R) of proof_nband.md).
5. The sharp range of ρ in Theorem 1. ρ₁ is sufficient and within a factor 3 in six of seven tested cases.
6. Families with other q and m. The proofs of Lemmas 1, 2, 3, 5, 6 use only m ≥ 0 and the shape of the matrix; Lemma 4 and the bounds (B1) to (B4) are specific to this q and m.
7. No independent referee and no outside expert has read this file (see the review record at the top).

## 11. Files

1. `proof_three_band.md`: this file.
2. `three_band_proof_check.py`: the checks of Section 7 (modes algebra, gap, chern, near, far, limit, conc, bounds).

No existing file was modified.
