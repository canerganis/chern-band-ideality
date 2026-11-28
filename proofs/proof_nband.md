# N bands at the same position: what can be proved about T versus the gap

Date: 2026-11-27. Companion to [proof_unconditional.md](proof_unconditional.md) (Theorem U, two bands). Written by a Fable agent in one session. Review record: read once by the session lead; refereed by Gemini 4 Neon through agy (reading only, `out_agy_referee_nband.txt`): no fatal finding, two fixable gaps and five minor points, all patched below and marked [patch]. No outside expert has read it.

Labels. [PROVEN]: every step is written out below. [INHERITED]: proved in proof_unconditional.md, used here with the changes that are listed. [CITED]: a standard theorem, named, not reproved. [NUMERICAL]: computed, not proven. [CONJECTURE]: believed, with the reason given, not proven. [OPEN]: I do not know.

## 0. Result in short

Setting: H(k) an N × N Hermitian matrix of trigonometric polynomials of range d, one isolated band with projector P(k), Chern number C = ±1, T = (1/2π)∫tr g − 1, D the smallest distance to the neighbouring bands, W the total spectral width, r = D/W.

1. **The target statement (1), T ≥ c(N, d)·r², is not proved in full.** What is proved is the same statement with a logarithm (Theorem A and Corollary A1): for every band of every such model

   T ≥ 2c₀·r² / (d²·log(πe·d²/r²)),

   with an absolute constant c₀ > 0 that does not depend on N or d. I did not compute c₀; the proof gives its existence through a Sobolev constant. The statement holds for every smooth degree one map T² → CP^{N−1}, band or not, in the form T ≥ c₀/(Λ²·log(2πe·Λ²)) with Λ² = max tr g.
2. **An exact inequality behind it (Theorem A0)** [PROVEN]: T ≥ λ₀/Λ², where λ₀ is the bottom of the spectrum of (1/4)(−Δ_A + F), the magnetic Schrödinger operator of the Berry connection of the band with the Berry curvature F as potential. The logarithm of item 1 enters through the bound λ₀ ≥ c/log (Lemma 6).
3. **Statement (1) without the logarithm is proved when the bubble sits at the gap scale (Theorem C)** [PROVEN, constant by compactness]: if some disc of radius K·r carries energy ∫tr g ≥ π, then T ≥ c(N, d, K)·r². The three band family of three_band.py is of this kind, so its T = O(r²) is the best possible order in this class.
4. **Extremal bands (Theorem D)** [PROVEN]: the pencil argument is correct and is written out with the diverging eigenvalues handled. Consequence: for the lowest or highest band, T → 0 forces r·(max tr g)^{1/2} → 0, uniformly in the model. So an extremal band never has a bubble at the gap scale, and T·log(1/r)/r² → ∞ (Corollary D2). With the logarithm free rigidity statement (R) of Section 6 this becomes T/r² → ∞.
5. **The linear law T ≥ c·D/W for extremal bands of N band models is open.** Theorem D gives D = o(W·λ) where λ is the bubble size; the linear law needs D = O(W·λ²). Section 6.3 shows that no argument local to the bubble can give this (an explicit affine pencil has a lowest band bubble with D/(Wλ) → 0 as slowly as one likes) and gives a heuristic global reason why the linear law should still hold [CONJECTURE].
6. **No counterexample to (1) was found**, and by item 1 none can beat r² by more than a logarithm. Section 6.4 lists what a counterexample would have to look like.
7. Expected sharp form [CONJECTURE]: liminf T·max tr g ≥ 1/π as T → 0, hence liminf T/r² ≥ 2/(πd²). The three band family has T/r² ≥ 16.3 [NUMERICAL, three_band_coeff.py], far above this.

## 1. Setup and conventions

(N1) Model. H(k) = Σ_{|R_x|,|R_y| ≤ d} c_R e^{ik·R}, c_R ∈ C^{N×N}, c_{−R} = c_R†, k ∈ T² = R²/2πZ². Eigenvalues E_1(k) ≤ … ≤ E_N(k). A band n is isolated if D = min_k min(E_n − E_{n−1}, E_{n+1} − E_n) > 0 (only the existing neighbours count). W = max_k E_N − min_k E_1 > 0, r = D/W ∈ (0, 1]. The band is extremal if n = 1 or n = N.

(N2) Geometry. P(k) the rank one eigenprojector, Q = 1 − P, ψ a local unit eigenvector. With z = k_x + i·k_y, ∂_z = (∂_x − i∂_y)/2, ∂_z̄ = (∂_x + i∂_y)/2:

tr g = |Q∂_xψ|² + |Q∂_yψ|² = (1/2)(‖∂_xP‖² + ‖∂_yP‖²) (Hilbert Schmidt norms), F = −2·Im⟨∂_xψ|Q|∂_yψ⟩, ∫F = 2πC,

e_z = |Q∂_zψ|² = (tr g − F)/4, e_z̄ = |Q∂_z̄ψ|² = (tr g + F)/4.

Check: |Q(∂_x + i∂_y)ψ|² = |Q∂_xψ|² + |Q∂_yψ|² + 2·Re(i⟨∂_xψ|Q|∂_yψ⟩) = tr g + F. All four densities are independent of the phase of ψ. |F| ≤ tr g.

(N3) Orientation. If C = −1 replace H(k_x, k_y) by H(k_x, −k_y). This keeps the range, the spectrum, D, W, tr g and the position of the band, and reverses F. So assume C = +1. Then

T = (1/2π)∫(tr g − F) = (2/π)∫e_z ≥ 0, ∫e_z̄ = π + ∫e_z. (1.1)

T = 0 would mean Q∂_zψ ≡ 0: the map k ↦ [ψ(k)] ∈ CP^{N−1} holomorphic in z̄. I call a map with e_z ≡ 0 ideal. Λ² denotes max_k tr g.

(N4) Conformal invariance. tr g·d²k, e_z·d²k and F·d²k are unchanged under k ↦ c + λκ. For a map defined on a disc these are the energy, the excess and the area of the map.

(N5) Cited facts.

(C3) Bernstein: a real trigonometric polynomial g of degree at most d in one variable has max|g′| ≤ d·max|g|.

(C5) Spectral theorem for a second order elliptic formally self adjoint operator on sections of a Hermitian line bundle over a compact surface: discrete spectrum, smooth eigensections, complete orthonormal system. [For example Lawson and Michelsohn, Spin Geometry, Theorem III.5.8.]

(C6) Sobolev inequality with linear growth of the constant: there is an absolute S such that ‖h‖_q² ≤ S·q·‖∇h‖₂² for every q ∈ [2, ∞) and every h ∈ H¹(T²) with ∫h = 0. [This is the inequality behind Trudinger's theorem. It follows from h = ∇G ∗ ∇h with the Green function G of the torus, |∇G(x)| ≤ c/|x| near 0, and Young's inequality with 1/s = 1/2 + 1/q, where ‖∇G‖_s ≤ c′·(2 − s)^{−1/s} ≤ c″·q^{1/2}.]

(C7) Removable singularity: a holomorphic map from a punctured disc to CP^{N−1} with finite area extends holomorphically over the puncture. [Holomorphic maps into Kähler manifolds are harmonic; then Sacks and Uhlenbeck, Ann. Math. 113 (1981), Theorem 3.6. For N = 2 this is (C2) of proof_unconditional.md.]

(C8) Analytic perturbation theory: a simple eigenvalue of a real analytic Hermitian matrix family and its eigenprojector are real analytic. [Kato, Perturbation Theory, II.1; or the implicit function theorem.]

(C9) Solvability of ∂_z̄u = A on a disc for smooth A (Cauchy transform), and the residue theorem.

## 2. Elementary bounds

**Lemma 1 (Bernstein for the matrix).** [PROVEN, uses (C3)] For every multi-index α ≠ 0 and every k, ‖∂^αH(k)‖ ≤ d^{|α|}·W/2 (operator norm).

Proof. Let E_c be the midpoint of the total spectrum, so ‖H(k) − E_c‖ ≤ W/2 for all k. For a fixed unit vector u the function k ↦ ⟨u, (H(k) − E_c)u⟩ is a real trigonometric polynomial of degree at most d in each variable, bounded by W/2. Applying (C3) in one variable at a time, |α| times, gives |⟨u, ∂^αH(k)u⟩| ≤ d^{|α|}W/2. ∂^αH(k) is Hermitian, so its norm is the supremum of this over u. ∎

**Lemma 2 (gradient bound).** [PROVEN] For an isolated band, tr g ≤ d²W²/(2D²) = d²/(2r²) at every k. Hence Λ² ≤ d²/(2r²).

Proof. Differentiate (H − E_n)ψ = 0 and apply Q: (H − E_n)Q∂_iψ = −Q(∂_iH)ψ. On the range of Q the operator H − E_n is invertible with inverse of norm at most 1/D. So |Q∂_iψ| ≤ ‖∂_iH‖/D ≤ dW/(2D) by Lemma 1. Sum the squares over i = x, y. ∎

**Lemma 3 (all derivatives at the gap scale).** [PROVEN] For every multi-index α there is C_α depending only on |α| with ‖∂^αP(k)‖ ≤ C_α·(dW/D)^{|α|} for all k.

Proof. Fix k₀ and let Γ be the circle |ζ − E_n(k₀)| = D/2. For |k_x − k_{0x}| + |k_y − k_{0y}| ≤ D/(2dW), Lemma 1 gives ‖H(k) − H(k₀)‖ ≤ D/4, so by Weyl's inequality every eigenvalue moves by at most D/4: E_n(k) is inside Γ and all other eigenvalues are outside, each at distance at least D/4 from Γ. So P(k) = (1/2πi)∮_Γ (ζ − H(k))^{−1}dζ with ‖(ζ − H(k))^{−1}‖ ≤ 4/D on Γ. Differentiating under the integral, ∂^α(ζ − H)^{−1} is a sum, with coefficients depending only on α, of products R·∂^{β₁}H·R ⋯ ∂^{β_m}H·R, R = (ζ − H)^{−1}, β₁ + … + β_m = α, β_i ≠ 0, 1 ≤ m ≤ |α|. Each product has norm at most (4/D)^{m+1}·d^{|α|}·(W/2)^m ≤ (4/D)·(2dW/D)^{|α|}, because W/D ≥ 1 and d ≥ 1. The contour has length πD. ∎

Lemma 3 says that P, looked at on the scale r/d, has all derivatives bounded. This is the only compactness used in Sections 4 and 5.

## 3. Theorem A: a lower bound for every degree one map, with a logarithm

This section uses nothing about H. P: T² → CP^{N−1} is any smooth map (a smooth field of rank one projectors), N ≥ 2, with C = +1 in the orientation (N3).

### 3.1 Sections of the band

A section is a smooth map σ: T² → C^N with Pσ = σ, that is σ(k) ∈ C·ψ(k). Sections form a module over the smooth functions; ⟨σ, τ⟩ = ∫σ†τ d²k, ‖σ‖² = ⟨σ, σ⟩. Covariant derivatives: ∇_μσ = P∂_μσ, ∇_z = (∇_x − i∇_y)/2, ∇_z̄ = (∇_x + i∇_y)/2. In a local unit frame, σ = ηψ and ∇_μσ = (∂_μη + ⟨ψ, ∂_μψ⟩η)ψ.

(F1) The N sections σ_i = Pe_i (e_i the standard basis) satisfy Σ_i|σ_i|² = tr P = 1 and ∇_z̄σ_i = P(∂_z̄P)e_i. Now P(∂_z̄P)P = 0 and P(∂_z̄P)Q = ψ·(Q∂_zψ)†, so

Σ_i|∇_z̄σ_i|² = ‖P∂_z̄P‖² = |Q∂_zψ|² = e_z, hence Σ_i‖∇_z̄σ_i‖² = ∫e_z = πT/2. (3.1)

In the same way Σ_i|∇_zσ_i|² = e_z̄ and Σ_μ|∇_μσ_i|² ≤ tr g for each i (because |∇_μσ_i| = |⟨Q∂_μψ, e_i⟩| ≤ |Q∂_μψ|). [patch] The same bound holds for Pe₀ with any unit vector e₀.

(F2) Integration by parts. For sections σ, τ: ∂_μ(σ†τ) = (∇_μσ)†τ + σ†∇_μτ, because σ†∂_μτ = σ†P∂_μτ. So ⟨σ, ∇_μτ⟩ = −⟨∇_μσ, τ⟩ and the adjoint of ∇_z̄ is −∇_z.

(F3) Curvature. [∇_x, ∇_y]σ = P[∂_xP, ∂_yP]σ (use ∂_yσ = (∂_yP)σ + P∂_yσ and P(∂_xP)P = 0). And ⟨ψ|∂_xP·∂_yP|ψ⟩ = ⟨∂_xψ|Q|∂_yψ⟩. So [∇_x, ∇_y] = 2i·Im⟨∂_xψ|Q|∂_yψ⟩ = −iF and

[∇_z, ∇_z̄] = (i/2)[∇_x, ∇_y] = F/2. (3.2)

(F4) Weitzenböck identity. By (F2), ‖∇_zσ‖² = −⟨σ, ∇_z̄∇_zσ⟩ and ‖∇_z̄σ‖² = −⟨σ, ∇_z∇_z̄σ⟩. With (3.2) and ‖∇_zσ‖² + ‖∇_z̄σ‖² = (1/2)(‖∇_xσ‖² + ‖∇_yσ‖²) =: (1/2)‖∇σ‖²:

‖∇_zσ‖² = (1/4)‖∇σ‖² + (1/4)∫F|σ|², ‖∇_z̄σ‖² = (1/4)‖∇σ‖² − (1/4)∫F|σ|². (3.3)

Consistency check: summing over σ_i gives ∫e_z̄ and ∫e_z = ∫(tr g ± F)/4, as in (N2).

(F5) Kato: |∂_μ|σ|| ≤ |∇_μσ| wherever σ ≠ 0, since ∂_μ|σ|² = 2·Re(σ†∇_μσ). So |σ| is Lipschitz and |∇|σ||² ≤ Σ_μ|∇_μσ|² almost everywhere.

(F6) Zeros. Let σ be a section with isolated zeros. Away from them the 1-form ω = (dη + ⟨ψ, dψ⟩η)/η is independent of the frame and dω = d⟨ψ, dψ⟩ = −iF·dx∧dy. Stokes on the complement of small discs around the zeros gives −2πi·C = −2πi·Σ_j ind_j, where ind_j is the winding number of η around the j-th zero. So Σ_j ind_j = C = 1. In particular every section has a zero.

### 3.2 The ideal sections form a space of dimension at most one

Let K = {σ : ∇_z̄σ = 0}.

**Lemma 4.** [PROVEN, uses (C9)] dim K ≤ 1.

Proof. Let σ ∈ K, σ ≢ 0. On a small disc write σ = ηψ and solve ∂_z̄u = ⟨ψ, ∂_z̄ψ⟩. Then ∂_z̄(e^uη) = e^u(∂_z̄η + ⟨ψ, ∂_z̄ψ⟩η) = 0, so e^uη is holomorphic in z. [patch] The set of points near which σ vanishes identically is open by definition and closed by the identity theorem applied to e^uη on discs, so it is empty because the torus is connected and σ ≢ 0. Hence the zeros of σ are isolated and each has winding number equal to its order, at least 1. By (F6), σ has exactly one zero z₀ and it is simple. For τ ∈ K the quotient f = τ/σ (quotient of the coefficients, frame independent) satisfies ∂_z̄f = 0 away from z₀ and has at most a simple pole there. Integrating f·dz over the boundary of a fundamental square (translated so that z₀ is not on its boundary [patch]) gives 0 by periodicity and 2πi·Res_{z₀}f by the residue theorem. So f has no pole, is holomorphic and bounded on the torus, hence constant. ∎

This already contains the known fact T > 0: if T = 0 then by (3.1) all σ_i are in K, so all are multiples of one section, ψ(k) is proportional to a fixed vector, and C = 0.

### 3.3 The quantity λ₀ and the exact inequality

Define

λ₀ = inf{ ‖∇_zσ‖²/‖σ‖² : σ a section, σ ≢ 0 } = bottom of the spectrum of (1/4)(−Δ_A + F), (3.4)

where −Δ_A = ∇_x*∇_x + ∇_y*∇_y is the Laplacian of the Berry connection and the equality is (3.3). [patch] This definition, Theorem A0 and Lemma 6 are for C = +1, that is after the reflection (N3). For C = −1 without the reflection the operator is (1/4)(−Δ_A − F); T and Λ² do not change under (N3), so Theorem A and Corollary A1 hold for |C| = 1 as stated.

**Lemma 5 (gap).** [PROVEN, uses (C5)] For every section σ orthogonal to K, ‖∇_z̄σ‖² ≥ λ₀‖σ‖².

Proof. The operator □ = −∇_z∇_z̄ is elliptic, formally self adjoint and nonnegative, with ⟨σ, □σ⟩ = ‖∇_z̄σ‖² and kernel K. By (C5) it suffices to show that every nonzero eigenvalue μ of □ is at least λ₀. Let □σ = μσ, μ > 0, and τ = ∇_z̄σ. Then ‖τ‖² = μ‖σ‖² ≠ 0 and −∇_z̄∇_zτ = ∇_z̄(□σ) = μτ, so ‖∇_zτ‖² = ⟨τ, −∇_z̄∇_zτ⟩ = μ‖τ‖². By the definition of λ₀, μ ≥ λ₀. ∎

**Theorem A0.** [PROVEN] For every smooth P: T² → CP^{N−1} with |C| = 1,

T ≥ λ₀/Λ², Λ² = max tr g.

Proof. Let Π be the orthogonal projection of the space of sections onto K. By (3.1) and Lemma 5,

πT/2 = Σ_i‖∇_z̄(σ_i − Πσ_i)‖² ≥ λ₀·Σ_i‖σ_i − Πσ_i‖² = λ₀·(4π² − Σ_i‖Πσ_i‖²),

using Σ_i‖σ_i‖² = ∫tr P = 4π². If K = 0 the last sum is 0. Otherwise K = C·θ with ‖θ‖ = 1 and ⟨θ, σ_i⟩ = ∫θ†Pe_i = (∫θ)†e_i, so Σ_i‖Πσ_i‖² = |v|² with v = ∫θ d²k ∈ C^N. If v ≠ 0 put e₀ = v/|v| and t(k) = ⟨e₀|P(k)|e₀⟩ = |Pe₀|². Then

|v| = ∫e₀†θ = ∫(Pe₀)†θ ≤ (∫t)^{1/2}·‖θ‖, so Σ_i‖Πσ_i‖² ≤ ∫t = 4π² − ∫(1 − t).

In all cases 4π² − Σ_i‖Πσ_i‖² ≥ ∫(1 − t) for some unit vector e₀. Now Pe₀ is a section, so by (F6) it vanishes at some k₀. By (F1) and (F5), √t = |Pe₀| is Lipschitz with constant Λ (the functions (t + δ²)^{1/2} are smooth with gradient at most Λ; let δ → 0 [patch]), so t(k) ≤ Λ²|k − k₀|². The disc of radius 1/Λ around k₀ is embedded in the torus, because Λ² ≥ mean of tr g = (1 + T)/2π gives 1/Λ ≤ (2π)^{1/2} < π. Therefore

∫(1 − t) ≥ ∫₀^{1/Λ}(1 − Λ²ρ²)·2πρ dρ = π/(2Λ²).

So πT/2 ≥ λ₀·π/(2Λ²). ∎

Remarks. (1) For a round bubble of size λ on a constant background, T ≈ λ²/2π and Λ² ≈ 2/λ², so TΛ² ≈ 1/π, while λ₀ is smaller: the test section θ gives λ₀ ≤ (1/2)∫F|θ|²/‖θ‖² ≈ 1/8π, and I expect λ₀ of order 1/log(1/λ), as for a Schrödinger operator with a concentrated potential of fixed mass in two dimensions [not proven; numerically λ₀ = 0.022, 0.020, 0.017 for ρ = 0.4, 0.3, 0.2 in the three band family]. The inequality loses this factor: the sections σ_i − Πσ_i have tails of size λ/|k|, whose L² norm is λ²·log(1/λ), and the proof only counts the core. (2) For a band, λ₀ is the lowest "Landau level" energy of a particle in the Berry curvature of the band with the curvature added as a potential; Theorem A0 with Lemma 2 reads T ≥ 2λ₀·r²/d².

### 3.4 Lower bound for λ₀

Let ℒ = log(2πe·Λ²). Since Λ² ≥ 1/2π, ℒ ≥ 1.

**Lemma 6.** [PROVEN, constants by existence, uses (C6)] There are absolute constants c₁, c₂ > 0 such that T·ℒ² ≤ c₁ implies λ₀ ≥ c₂/ℒ.

Proof. Let σ be a section with ‖σ‖² = 4π², g = |σ|, m the mean of g, h = g − m, ε = ‖∇g‖₂². By (3.3) and (F5), 4‖∇_zσ‖² ≥ ε + ∫F₊g² − ∫F₋g², with F = F₊ − F₋. Facts: F₊ ≤ Λ², F₋ ≤ Λ², F₋ ≤ 2e_z (because F = 2(e_z̄ − e_z)), ∫F₋ ≤ πT, ∫F₊ = 2π + ∫F₋. Poincaré on the torus gives ‖h‖₂² ≤ ε, so 1 − ε/4π² ≤ m² ≤ 1. Assume T ≤ 1/π.

Take p′ = 2ℒ ≥ 2 and 1/p = 1 − 1/p′. For G = F₊ or F₋, ‖G‖_p ≤ ‖G‖_∞^{1/p′}·‖G‖₁^{1/p} and ‖G‖_∞^{1/p′} ≤ max(1, Λ²)^{1/(2ℒ)} ≤ e^{1/2}. By Hölder and (C6) with q = 2p′:

∫F₊h² ≤ ‖F₊‖_p‖h‖_q² ≤ e^{1/2}·3π·S·4ℒ·ε =: S₁ℒε,

∫F₋h² ≤ e^{1/2}·(πT)^{1/2}·S·4ℒ·ε (here ‖F₋‖₁^{1/p} ≤ (πT)^{1/2} because πT ≤ 1 and 1/p ≥ 1/2).

From g² ≥ m²/2 − h² and g² ≤ 2m² + 2h²:

∫F₊g² ≥ πm² − S₁ℒε, ∫F₋g² ≤ 2πT + 8e^{1/2}S(πT)^{1/2}ℒε.

Choose c₁ so small that 8e^{1/2}S(πc₁)^{1/2} ≤ 1/4 and c₁ ≤ 1/π. If Tℒ² ≤ c₁, the last term is at most ε/4. Then two lower bounds hold for X = 4‖∇_zσ‖²:

X ≥ (3/4)ε − 2πT (drop F₊ ≥ 0), X ≥ πm² − S₁ℒε − 2πT.

Let ε₁ = min(π/(4S₁ℒ), 2π²). If ε ≥ ε₁ the first bound gives X ≥ (3/4)ε₁ − 2πT. If ε < ε₁ then m² ≥ 1/2 and the second gives X ≥ π/4 − 2πT. Since ℒ ≥ 1, in both cases X ≥ c₃/ℒ − 2πT with c₃ = min(3π/(16S₁), π/4). Shrinking c₁ further so that 2πc₁ ≤ c₃/2 gives 2πT ≤ c₃/(2ℒ) and X ≥ c₃/(2ℒ). Hence λ₀ ≥ c₃/(32π²ℒ). ∎

**Theorem A.** [PROVEN] There is an absolute constant c₀ > 0 such that every smooth P: T² → CP^{N−1} with |C| = 1 satisfies

T ≥ c₀ / (Λ²·log(2πe·Λ²)).

Proof. If Tℒ² ≤ c₁, Theorem A0 and Lemma 6 give T ≥ c₂/(Λ²ℒ). Otherwise T > c₁/ℒ². The function x/log(2πe·x) is increasing for x ≥ 1/2π with value 1/2π at the left end, so Λ²/ℒ ≥ 1/2π and c₁/ℒ² ≥ (c₁/2π)/(Λ²ℒ). Take c₀ = min(c₂, c₁/2π). ∎

**Corollary A1 (all bands, all N).** [PROVEN] For every isolated band with |C| = 1 of an N band model of range d,

T ≥ 2c₀·r² / (d²·log(πe·d²/r²)).

Proof. x·log(2πe·x) is increasing for x ≥ 1/2π and Λ² ≤ d²/(2r²) by Lemma 2. ∎

The constant does not depend on N. The bound is statement (1) of the task up to the factor log(1/r). It also shows directly, without a compactness argument, that T is bounded below by a positive constant when r is bounded below.

## 4. Theorem C: statement (1) without the logarithm when the bubble is at the gap scale

Concentration function of a band: Q(ρ) = max_c ∫_{|k−c|<ρ} tr g d²k. Since tr g ≤ d²/(2r²), Q(ρ) ≥ π forces ρ ≥ 2^{1/2}·r/d. The hypothesis below says that half of the minimal energy 2π sits in a disc whose radius is a fixed multiple of r.

### 4.1 Two lemmas

**Lemma L (ideal maps of the plane).** [PROVEN, uses (C7)] Let Φ: R² → CP^{N−1} be smooth with e_z ≡ 0 and ∫_{R²}tr g ≤ 2π. Then Φ is constant, or Φ(κ) = [a + κ̄·b] with a, b ∈ C^N linearly independent (κ̄ = κ_x − iκ_y). In the second case ∫tr g = 2π.

Proof. Φ is holomorphic in κ̄ and has finite area ∫F = ∫tr g. By (C7) it extends holomorphically over ∞, so it is a holomorphic map of the Riemann sphere, given by N polynomials in κ̄ without common zero, of maximal degree m. Its area is 2πm [CITED: the area of a holomorphic curve in CP^{N−1} is its degree times the area of a line, because F·d²k is the pull back of a closed form; for the line Φ = [1 : κ̄] one computes F = 2/(1 + |κ|²)², ∫F = 2π]. So m ≤ 1. If m = 0, Φ is constant. If m = 1, Φ = [a + κ̄b], and a, b are independent because otherwise the N polynomials would have a common factor. ∎

**Lemma P (projection to CP¹).** [PROVEN] Let N ≥ 3 and P: T² → CP^{N−1} smooth with C = 1. For a two dimensional subspace Π ⊂ C^N with orthogonal projection p_Π, let Z_Π = {k : p_Πψ(k) = 0}. If Z_Π = ∅, then n_Π(k) = [p_Πψ(k)] ∈ P(Π) ≅ CP¹ is a smooth map with Chern number 1 and

e_z(n_Π) ≤ e_z(P)/|p_Πψ|² pointwise. (4.1)

For almost every Π (invariant probability measure μ on the Grassmannian Gr(2, N), μ(Gr) = 1 [patch]) Z_Π = ∅, and

∫_{Gr(2,N)} T(n_Π) dμ(Π) ≤ (N − 1)·T(P). (4.2)

Proof. Let χ = p_Πψ/|p_Πψ|. Then ∂_z(p_Πψ) = p_Π(Q∂_zψ) + (p_Πψ)⟨ψ, ∂_zψ⟩, and the second term is parallel to χ, so (1 − χχ†)∂_zχ = (1 − χχ†)p_Π(Q∂_zψ)/|p_Πψ|. This is (4.1). The map v ↦ p_Πv is a nowhere vanishing linear map from the line C·ψ(k) to the line C·χ(k), so the two line bundles are isomorphic and have the same Chern number. The set of pairs (k, Π) with Π ⊥ ψ(k) is a manifold of dimension 2 + dim Gr(2, N − 1) = 4N − 10, and dim Gr(2, N) = 4N − 8, so its image in Gr(2, N) has measure zero (Sard). For a fixed unit vector ψ and Π distributed by μ, x = |p_Πψ|² has the Beta(2, N − 2) density x(1 − x)^{N−3}/B(2, N − 2) (equivalently: for a uniform unit vector the squared moduli of the coordinates are Dirichlet(1, …, 1) and x is the sum of two of them). Hence the mean of 1/x is B(1, N − 2)/B(2, N − 2) = N − 1. Integrate (4.1) over k and Π and use Fubini and (1.1). ∎

[NUMERICAL] `nband_check.py proj`: Monte Carlo means of 1/x are 2.003, 2.997, 5.006 for N = 3, 4, 6.

### 4.2 The inherited Stokes step

The following is Step 2 of the proof of Theorem U in proof_unconditional.md, with Lemma 5 there, stripped of what it does not need.

**Lemma B (a C¹ bubble costs its size squared).** [INHERITED, with the changes listed] Let n_j: T² → S² be smooth maps of degree one in the orientation (S2) of proof_unconditional.md (which is (N3) here), T(n_j) = (1/8π)∫|∇n_j|² − 1. Suppose there are points c_j, scales λ_j → 0, a rotation R and μ ≠ 0 with R·n_j(c_j + λ_jκ) → N_μ(κ) in C¹ on every compact subset of R², N_μ the Belavin Polyakov map of (S5) there. Then

liminf T(n_j)/λ_j² ≥ c_B/|μ|², with an absolute constant c_B > 0.

Proof by reference. Take the pole p on the equator (p·ẑ = 0), the cap radius ε = π/4, and run Step 2 of the proof of Theorem U with S ≡ 1. What is used there: (a) C¹ convergence on a disc D̄′ containing N_μ^{−1}(V̄), which is the hypothesis; (b) the signed preimage count +1 for regular values, which is the degree; (c) Sard and Lemma 5 of that file, which hold for any smooth map; (d) the two bounds I_j ≤ 4π²(1 + W̄²)² and |X_j| ≤ 4π², which are trivial. What is not used: that n_j comes from a polynomial h_j, and the almost everywhere convergence n_j → e_∞ (there it serves only to evaluate lim I_j and to make |X_j| → 0, which improve the constant). The inequality before (5.1) there then reads

T(n_j)^{1/2}·[(π/2)^{1/2}·2π(1 + W̄²) + π·C_ε] ≥ (2πλ_j/|μ|)·(1 − o(1)), W̄ = cot(π/16), C_ε = 2W̄²(π/2)^{1/2}(1 + tan²(π/8)),

which gives the claim. ∎

### 4.3 The theorem

**Theorem C.** [PROVEN, constant by compactness] For every N ≥ 2, d ≥ 1 and K ≥ 1 there is c = c(N, d, K) > 0 such that every isolated band with |C| = 1 of an N band model of range d with Q(K·r) ≥ π satisfies T ≥ c·r².

Proof. Suppose not. Then there are bands with Q_j(Kr_j) ≥ π and T_j/r_j² → 0. Since T_j ≥ c(r_j, d) > 0 by Corollary A1, with c(·, d) bounded below on [r₀, 1] for every r₀ > 0, necessarily r_j → 0, and then T_j → 0. Scale H_j so that W_j = 1; this changes nothing else.

Step 1, the limit at the gap scale. Let c_j be a centre with ∫_{|k−c_j|<Kr_j} tr g_j ≥ π and P̃_j(κ) = P_j(c_j + r_jκ). By Lemma 3, ‖∂_κ^αP̃_j‖ ≤ C_α·d^{|α|} for all j, α. By Arzelà Ascoli and a diagonal sequence, a subsequence converges in C^∞ on compact sets to a smooth field Φ of rank one projectors on R². By (N4), for every R and all large j (so that the disc of radius Rr_j is embedded),

∫_{|κ|<R} tr g(Φ) = lim ∫_{|κ|<R} tr g(P̃_j) ≤ lim 2π(1 + T_j) = 2π, ∫_{|κ|<R} e_z(Φ) = lim ∫_{|κ|<R} e_z(P̃_j) ≤ lim πT_j/2 = 0,

and ∫_{|κ|<K} tr g(Φ) ≥ π. So Φ is ideal, has energy at most 2π and is not constant. By Lemma L, Φ(κ) = [a + κ̄b] with a, b independent. Let Π₀ = span(a, b).

Step 2, projection. If N = 2 put n_j = P_j. If N ≥ 3 let G = {Π ∈ Gr(2, N) : |p_Πv|² ≥ |v|²/2 for all v ∈ Π₀}. G is closed, contains a neighbourhood of Π₀, and μ(G) = m_N > 0 depends only on N by unitary invariance. By (4.2), ∫_G T(n_{Π,j})dμ ≤ (N − 1)T_j, so there is Π_j ∈ G with Z_{Π_j} = ∅ for the map P_j and

T(n_j) ≤ (N − 1)·T_j/m_N, n_j = n_{Π_j,j}. (4.3)

Pass to a subsequence with Π_j → Π_∞ ∈ G, with orthonormal bases (u_j¹, u_j²) of Π_j converging to a basis (u¹, u²) of Π_∞. In these bases n_j(k) = [⟨u_j¹, ψ_j(k)⟩ : ⟨u_j², ψ_j(k)⟩]. On a compact set of κ the vectors a + κ̄b stay in Π₀, where |p_{Π_j}v| ≥ |v|/2^{1/2}, so the denominators stay away from zero and

n_j(c_j + r_jκ) → n_∞(κ) = [⟨u¹, a⟩ + κ̄⟨u¹, b⟩ : ⟨u², a⟩ + κ̄⟨u², b⟩] in C¹ on compact sets.

p_{Π_∞} is injective on Π₀, so the two linear forms in κ̄ are independent and n_∞ is a Möbius function of κ̄. As in Step f of Lemma 3 of proof_unconditional.md, there are a rotation R, κ₁ and μ ≠ 0 with R·n_∞(κ₁ + κ) = N_μ(κ).

Step 3, conclusion. [patch] For N = 2, n_j = P_j has Chern number 1 and T(n_j) = T_j, the limit of Step 1 is already a Möbius function of κ̄, and (4.3) is read with the factor 1. For N ≥ 3: n_j has Chern number 1 by Lemma P, so it is a degree one map in the orientation (N3), and under the identification of CP¹ with S² its T is (1/8π)∫|∇n_j|² − 1. Lemma B applies with centres c_j + r_jκ₁ and scales λ_j = r_j: liminf T(n_j)/r_j² ≥ c_B/|μ|² > 0. With (4.3), liminf T_j/r_j² ≥ m_N·c_B/((N − 1)|μ|²) > 0. Contradiction. ∎

Remarks. (1) The three band family of three_band.py has its bubble (ρ, q, 0) at scale ρ with gap ρ, so Q(Kr) ≥ π for a fixed K, and T/ρ² → c(μ, κ) [NUMERICAL, the user's result]. Theorem C says that within this class the order r² cannot be beaten, so for middle bands the exponent 2 in (1) is optimal. (2) The proof does not give the sharp constant, because (4.3) loses the factor (N − 1)/m_N and Lemma B is used without the far field. (3) What Theorem C does not cover: bands in which no disc of radius Kr carries energy π, however large K. For those only Corollary A1 is available.

## 5. Theorem D: extremal bands have no bubble at the gap scale

### 5.1 The pencil statement

**Proposition D1 (extremal eigenlines of affine pencils).** [PROVEN, uses (C8)] Let V be a finite dimensional Hilbert space, A, B₁, B₂ Hermitian on V, L(κ) = A + xB₁ + yB₂ for κ = (x, y) ∈ R². Suppose the lowest eigenvalue E(κ) of L(κ) is simple for every κ ∈ R², and its eigenline Φ(κ) has e_z ≡ 0 (or e_z̄ ≡ 0) on a nonempty open set U. Then Φ is constant on R². The same holds for the highest eigenvalue.

Proof. Take e_z ≡ 0; the other case is the same with z and z̄ exchanged, and the highest eigenvalue is the lowest of −L. Let B = (B₁ + iB₂)/2, so that ∂_zL = B†, ∂_z̄L = B, L(κ) = A + zB† + z̄B.

Step 1. By (C8), E and the eigenprojector are real analytic on R². Let ψ be a local unit eigenvector on a disc U′ ⊂ U. Apply ∂_z to (L − E)ψ = 0:

(B† − ∂_zE)ψ + (L − E)∂_zψ = 0.

Since (L − E)ψ = 0, (L − E)∂_zψ = (L − E)Q∂_zψ, and Q∂_zψ = 0 on U′ because e_z = 0. So B†ψ(κ) = (∂_zE(κ))·ψ(κ) on U′: ψ(κ) is an eigenvector of the constant matrix B†.

Step 2. κ ↦ ∂_zE(κ) is continuous on the connected set U′ and takes values in the finite spectrum of B†. So it is a constant, call it β̄. E is real, so ∂_z̄E = β and E(κ) = E₀ + β̄z + βz̄ = E₀ + b₁x + b₂y on U′, with b₁ = 2·Re β, b₂ = 2·Im β.

Step 3. E is real analytic on the connected set R² and equals an affine function on U′, hence everywhere.

Step 4. E(κ) is the lowest eigenvalue, so M(κ) = L(κ) − E(κ) = (A − E₀) + x(B₁ − b₁) + y(B₂ − b₂) is positive semidefinite for every κ ∈ R². Fix (x, y) and replace it by (tx, ty): dividing by |t| and letting t → +∞ and t → −∞ gives x(B₁ − b₁) + y(B₂ − b₂) ≥ 0 and ≤ 0. So B₁ = b₁·1 and B₂ = b₂·1, L(κ) = A + (b₁x + b₂y)·1, and the eigenvectors of L(κ) are those of A for every κ. ∎

Remarks. (1) Holomorphy enters only through Steps 1 and 2: it makes the eigenvalue affine. Extremality enters only in Step 4: an affine pencil that is semidefinite on the whole plane is constant. (2) For a middle eigenvalue Step 4 fails and the statement is false: L = [[0, 0, −q̄], [0, 0, ρ], [−q, ρ, 0]] with q = x + iy (the pencil of three_band.py at m = 0) has the eigenvalue 0, in the middle of 0, ±(ρ² + |q|²)^{1/2}, with eigenvector (ρ, q, 0), a bubble of size ρ with gap ρ. This eigenline is holomorphic in z (the case e_z̄ ≡ 0), B = ∂_z̄L has the single entry B₁₃ = −1 and B(ρ, q, 0)ᵀ = 0, so Steps 1 to 3 hold with β = 0 and E ≡ 0. (3) For N = 3 the computation can be done by hand in general: a nonconstant eigenline [a + zb] with e_z̄ ≡ 0 forces, in a suitable basis and after an affine change of z, L − E = [[0, 0, αz̄], [0, 0, −α], [ᾱz, −ᾱ, δ + 2Re(γ̄z)]], whose eigenvalue 0 lies strictly between the two roots of λ² − (δ + 2Re(γ̄z))λ − |α|²(1 + |z|²). So for three bands the bubble band is always the middle one, and the family of three_band.py is, at the level of the pencil, the general case up to the two parameters δ, γ.

### 5.2 The theorem for lattice models

**Theorem D.** [PROVEN] Fix N ≥ 2 and d ≥ 1. For every ε > 0 there is δ = δ(ε, N, d) > 0 such that every extremal isolated band with |C| = 1 of an N band model of range d with T ≤ δ satisfies

r·Λ ≤ ε, that is max_k tr g ≤ ε²·W²/D².

In words: as T → 0 the gradient bound of Lemma 2 is missed by an arbitrarily large factor. With λ = 1/Λ (the size of the smallest feature of the band), D = o(W·λ).

Proof. For the highest band replace H by −H. Suppose the statement fails for some ε > 0: there are lowest bands with T_j → 0 and r_jΛ_j ≥ ε. By Corollary A1, r_j → 0. Scale H_j so that W_j = 1. Then Λ_j ≥ ε/r_j → ∞. Put λ_j = 1/Λ_j → 0, so that D_j = r_j ≥ ελ_j, and let k_j be a maximum point of tr g_j.

Step 1, rescaling. Let H̃_j(κ) = (H_j(k_j + λ_jκ) − E_{1,j}(k_j))/λ_j. Its lowest eigenprojector at κ is P̃_j(κ) = P_j(k_j + λ_jκ), and its gap above the lowest eigenvalue is at least D_j/λ_j ≥ ε for every κ. By Lemma 1, ∂_κ^αH̃_j = λ_j^{|α|−1}(∂^αH_j)(k_j + λ_jκ) has norm at most d/2 for |α| = 1 and at most λ_j^{|α|−1}d^{|α|}/2 → 0 for |α| ≥ 2. So

H̃_j(κ) = A_j + xB_{1,j} + yB_{2,j} + R_j(κ), A_j = H̃_j(0) ≥ 0, ‖B_{i,j}‖ ≤ d/2, ‖R_j(κ)‖ ≤ λ_jd²|κ|² → 0 on compact sets.

A_j has the simple eigenvalue 0 and all other eigenvalues at least ε.

Step 2, convergence of the band. By Lemma 3, ‖∂_κ^αP̃_j‖ ≤ C_α(dλ_j/D_j)^{|α|} ≤ C_α(d/ε)^{|α|}. A subsequence converges in C^∞ on compact sets to a field Φ of rank one projectors. tr g(Φ)(0) = lim λ_j²·tr g_j(k_j) = 1, so Φ is not constant. For every R, ∫_{|κ|<R} e_z(Φ) = lim ∫_{|κ|<R} e_z(P̃_j) ≤ lim πT_j/2 = 0, so e_z(Φ) ≡ 0 on R².

Step 3, Φ is the lowest eigenline of an affine pencil. Conjugating H̃_j by a unitary U_j changes P̃_j to U_j†P̃_jU_j; choosing U_j to diagonalise A_j and passing to a subsequence with U_j → U (which replaces Φ by U†ΦU, still ideal and not constant), assume A_j = diag(0, a_{2,j}, …, a_{N,j}) with ε ≤ a_{2,j} ≤ … ≤ a_{N,j}. Pass to a subsequence with a_{i,j} → a_i ∈ [ε, ∞] and B_{i,j} → B_i. Let m be the number of indices with a_i < ∞ (the index 1 counts), V = span(e_1, …, e_m), V′ its complement, and

L(κ) = diag(0, a_2, …, a_m) + xB₁^{VV} + yB₂^{VV} on V.

Claim: for every κ, the lowest eigenvalue of L(κ) is simple, the next one is at least ε above it, and Φ(κ) is the projector onto its eigenvector (extended by 0 on V′).

Fix κ. Let φ_j be a unit lowest eigenvector of H̃_j(κ) with eigenvalue ε̃_j; |ε̃_j| ≤ d|κ| because eigenvalues are Lipschitz with the constant of Lemma 1. In the block form with respect to V ⊕ V′ the off diagonal blocks of H̃_j(κ) come only from B_{i,j} and R_j and are bounded by C(1 + |κ|²), while the V′V′ block is at least a_{m+1,j} − C(1 + |κ|²) → ∞. The V′ row of the eigenvalue equation gives |φ_j^{V′}| ≤ ‖(H̃_j^{V′V′} − ε̃_j)^{−1}‖·C(1 + |κ|²) → 0. The V row gives (H̃_j^{VV} − ε̃_j)φ_j^V → 0 and H̃_j^{VV}(κ) → L(κ). Along a subsequence φ_j^V → φ, a unit vector of V, ε̃_j → ε*, and L(κ)φ = ε*φ. By the min max principle the lowest eigenvalue of H̃_j(κ) is at most the lowest eigenvalue of its compression H̃_j^{VV}(κ), which tends to that of L(κ); so ε* is the lowest eigenvalue of L(κ). If m ≥ 2, the second eigenvalue of H̃_j(κ) is at most the second eigenvalue of the compression, and at least ε̃_j + ε; in the limit the second eigenvalue of L(κ) is at least ε* + ε. [patch] If m = N then V′ = {0}, H̃_j(κ) → L(κ) directly and the V′ step is empty. The case m = 1 is excluded at the end of this step using only |φ_j^{V′}| → 0; the statement about the second eigenvalue is for m ≥ 2. So the lowest eigenvalue is simple, φ is unique up to phase, and the whole sequence of projectors converges to |φ⟩⟨φ|, which is therefore Φ(κ). If m = 1, Φ(κ) = |e_1⟩⟨e_1| for all κ, which contradicts Step 2; so m ≥ 2.

Step 4. Proposition D1 applies to L on V with U = R²: Φ is constant. This contradicts Step 2. ∎

**Corollary D2 (extremal bands beat r²/log).** [PROVEN] For extremal isolated bands with |C| = 1 of N band models of range d, T·log(1/r)/r² → ∞ as r → 0, uniformly: for every M there is r_M(N, d) > 0 such that r ≤ r_M implies T ≥ M·r²/log(1/r).

Proof. Otherwise there are extremal bands with r_j → 0 and T_j ≤ M·r_j²/log(1/r_j) → 0. By Theorem D, ε_j = r_jΛ_j → 0. By Theorem A and monotonicity of x·log(2πe·x), T_j ≥ c₀r_j²/(ε_j²·log(2πe·ε_j²/r_j²)) ≥ c₀r_j²/(3ε_j²·log(1/r_j)) for large j. So T_j·log(1/r_j)/r_j² ≥ c₀/(3ε_j²) → ∞. ∎

**Corollary D3 (no gap scale bubble in an extremal band).** [PROVEN] For every K, an extremal band with |C| = 1 and Q(K·r) ≥ π has T > δ(1/(2K), N, d), the δ of Theorem D.

Proof. Q(Kr) ≥ π gives π ≤ πK²r²Λ², so rΛ ≥ 1/K > 1/(2K). By Theorem D with ε = 1/(2K), T ≤ δ is impossible. ∎

So the class covered by Theorem C contains no nearly ideal extremal bands at all. The mechanism of three_band.py (bubble size equal to the gap) is available to middle bands only.

## 6. What is not proved, and why I think it is true

### 6.1 The missing statement for (1)

(R) [CONJECTURE] There is c_R > 0 such that every smooth map P: T² → CP^{N−1} with |C| = 1 satisfies T ≥ c_R/Λ², Λ² = max tr g.

Theorem A is (R) with an extra factor 1/log(2πe·Λ²). With (R) and Lemma 2, statement (1) holds with c = 2c_R/d², and Corollary D2 becomes T/r² → ∞ for extremal bands.

Why I believe (R). For maps of small T the energy 2π(1 + T) should concentrate in one bubble of size λ on a nearly constant background (concentration compactness for the minimal energy in the degree one class), and then T ≥ (λ²/2π)(1 − o(1)) by the Stokes argument of Lemma B with the far field, while Λ² ≥ 2/λ². For maps from the sphere to the sphere this kind of quantitative rigidity is in the literature (Bernand-Mantel, Muratov and Simon; Topping; Hirsch and Zemas; I recall these from memory and could not open them in this session). For the torus the README cites arXiv 2602.10913 and 2603.25361 second hand. I did not find a way to prove (R) here: without the polynomial structure used in Proposition 4 of proof_unconditional.md, or the C^∞ bounds at scale r used in Theorem C, I have no control on a bubble whose size is much larger than r but which is decorated by features of size r.

Why the method of Section 3 does not give (R). In Theorem A0 I expect the true size of λ₀ for a bubble to be about 1/log(1/λ) (Remark 1 there), so the loss sits in that inequality and not only in Lemma 6. It is compensated in reality by the logarithmic tails of σ_i − Πσ_i (Remark 1 after Theorem A0). A proof along these lines would need a lower bound ∫(1 − t) ≥ c·log(Λ)/Λ², that is, a proof that 1 − t cannot decay faster than (λ/|k|)² away from the core. For an exactly ideal map on an annulus this follows from the subharmonicity of log|w|² and the winding of the bubble; I did not carry out the version with errors.

### 6.2 Expected sharp constants

[CONJECTURE] liminf T·Λ² ≥ 1/π along any sequence of degree one maps with T → 0; consequently liminf T/r² ≥ 2/(πd²) for bands, the same number as in Theorem U but multiplying r² instead of r. Source: T ≈ λ²/2π for a bubble of size λ on the square torus (the value in (5.1) of proof_unconditional.md with A = 1) and tr g = 2/λ² at its centre.

[NUMERICAL] `nband_check.py spectral`: T·Λ² = 0.84, 0.96, 0.82 for three members of the three band family (above 1/π = 0.318). The lower band of the Qi Wu Zhang model at m = 1 has T·Λ² = 0.212 with T = 0.42: the constant 1/π is asymptotic, it is not a bound for all maps, and c_R ≤ 0.212. For the three band family T/r² → c·W² ≥ 16.3 (three_band_coeff.py), against 2/π = 0.64: the family is far from the conjectured bound, because Lemma 2 is far from equality for it (max tr g·2r²/d² is about 0.03 to 0.1).

### 6.3 Extremal bands and the linear law

[OPEN] Is there c(N, d) > 0 with T ≥ c·D/W for every extremal band with |C| = 1?

What is proved: D = o(W·λ) with λ = 1/Λ (Theorem D), and T ≥ c₀λ²/log (Theorem A). What the linear law needs in addition to (R): D ≤ C(N, d)·W·λ² for nearly ideal extremal bands. For N = 2 this is the Bernstein step (5.3) of proof_unconditional.md.

The local argument cannot be improved. [PROVEN by the formula, NUMERICAL for the table] The affine pencil

L_Δ = [[−1/(2Δ), z̄/Δ, 0], [z/Δ, 1/(2Δ), z̄], [0, z, Δ]], z = x + iy,

has, for large Δ, a lowest band that is a bubble of size one in the plane of the first two basis vectors: eliminating the third level at second order gives the two band matrix [[−1/(2Δ), z̄/Δ], [z/Δ, 1/(2Δ) − |z|²/Δ]], which is (1/(2Δ))·(Belavin Polyakov form with μ = 1) plus a multiple of the identity. Its gap is of order 1/Δ while ‖B_i‖ is of order one, so δ = (gap)·Λ/‖B‖ → 0 like 1/Δ, in agreement with Theorem D, but the wrong chirality share of the energy tends to zero:

| Δ | share of the wrong chirality | energy in the box [−4, 4]² | δ |
|---|---|---|---|
| 2 | 8.3e-2 | 8.36 | 0.63 |
| 4 | 2.5e-2 | 7.73 | 0.34 |
| 8 | 4.0e-3 | 6.95 | 0.175 |
| 16 | 3.1e-4 | 6.36 | 0.088 |
| 32 | 1.7e-5 | 6.10 | 0.044 |
| 64 | 1.0e-6 | 6.01 | 0.022 |

(`nband_check.py ladder`; the share falls like δ⁴.) In lattice units: a lowest band bubble of size λ, a partner band at distance D, and a third band at distance Δ₃ = Δ·λ·W above, give D of order W²λ²/Δ₃, which is much larger than Wλ² when Δ₃ is much smaller than W. So every exponent between 1 and 2 in D ~ λ^p is consistent with what happens near the bubble. A proof of the linear law must use the rest of the torus.

Heuristic for the linear law [CONJECTURE, not a proof]. In the example the lowest band state near the bubble is [−t/(a·z) : 1 : −G·z] to leading order, where G = c/Δ₃ is the slope of the admixture of the third band, c ≤ dW/2 is the coupling and a = G·c is the Hessian that sets D ≈ a·λ². The admixture w₃ = −G·z cannot continue: it must stay small on the whole torus (an excursion of order one outside the bubble costs energy that is not available when T → 0), so it has to be cut off on some scale ρ₀ ≥ λ, and the cut off region contributes about G²ρ₀² to T. Together with the bubble's own λ²/2π: T ≳ max(1, G²)·λ², D ≈ G·c·λ², so D/T ≲ c·G/max(1, G²) ≤ dW/2. The same count with Bernstein's inequality for the trigonometric polynomial that plays the role of the coupling gives G = O(d). What is missing: a proof that the admixture has this two scale form, and a treatment of more than one intermediate band (a hierarchy of clusters at different distances).

Earlier numerical evidence [INHERITED from the README, item 3 of "Beyond the constraints"]: for the lowest band a third orbital at the same position did not lower T at fixed r in a local optimisation. I did not rerun it.

### 6.4 Is (1) false? What a counterexample would need

I found no counterexample, and I do not expect one. By the proved results a sequence of bands with T/r² → 0 would have to satisfy all of the following.

1. T ≥ 2c₀r²/(d²·log(πe·d²/r²)) (Corollary A1): it can beat r² by at most a logarithm.
2. For every fixed K, Q(K·r) < π for large j (Theorem C): no disc of radius K·r carries half of the minimal energy. The bubble, in the sense of energy, is much larger than r.
3. It violates (R), so the maps would be counterexamples to a rigidity statement that I believe is known for general smooth maps.
4. If r·Λ stays bounded below, there are features of size r with small energy sitting on a much larger bubble. If r·Λ → 0, Theorem A gives T·log/r² → ∞ and the window closes further.

Middle bands reach T of order r² (three_band.py), so (1) is sharp in the exponent if it is true. Extremal bands cannot reach it (Corollary D2).

## 7. Numerical checks

None of this is part of a proof. All on CPU, script `nband_check.py`, each mode under two minutes (spectral 55 s, pencil 90 s, the others under 10 s).

A. Theorem A0 and its ingredients [NUMERICAL, `nband_check.py spectral`]. Lattice gauge discretisation: link phases u_μ = phase⟨ψ_k, ψ_{k+μ}⟩, covariant five point Laplacian, plaquette curvature. K_small = (1/4)(−Δ_A − F) is the form ‖∇_z̄σ‖², K_main = (1/4)(−Δ_A + F) is ‖∇_zσ‖² (for C = +1).

| model | L | T | Λ² | lowest eigenvalue of K_small | first excited of K_small | λ₀ = bottom of K_main | λ₀/Λ² | \|M\|²/(2π³) |
|---|---|---|---|---|---|---|---|---|
| three band, ρ = 0.4 (middle band) | 256 | 0.0678 | 12.5 | −3e-5 | 0.02208 | 0.02183 | 0.00175 | 0.0175 |
| three band, ρ = 0.3 | 256 | 0.0434 | 22.1 | −5e-5 | 0.02028 | 0.01962 | 0.00089 | 0.0110 |
| three band, μ = 0.3, κ = 4, ρ = 0.3 | 256 | 0.0371 | 22.1 | −4e-5 | 0.02170 | 0.02110 | 0.00096 | 0.0138 |
| Qi Wu Zhang, m = 1, lower band | 128 | 0.4247 | 0.50 | −4e-6 | 0.04912 | 0.04913 | 0.0983 | 0.2157 |
| random N = 4, range 1, lowest band | 160 | 6.107 | 78 | 2e-4 | 0.04897 | 0.04951 | 0.00063 | 0.2715 |

What the table tests. (i) Lemma 4: K_small has one eigenvalue at zero and the next one is separated. (ii) Lemma 5 and (3.2), (3.3): the first excited eigenvalue of K_small equals the bottom of K_main; for ρ = 0.3 the difference is 0.0026, 0.0007, 0.0003 at L = 128, 256, 400, a second order discretisation error. A sign error in the curvature or in the Weitzenböck identity would show here. (iii) Theorem A0: T ≥ λ₀/Λ² holds with a large margin (factor 4 to 10⁴); the margin is the logarithm and the crude core estimate. (iv) Σ_i⟨σ_i, K_small σ_i⟩ = πT/2 to within 1.5 percent in all rows (identity (3.1)). (v) The last column is a second exact inequality that I did not use in the proofs: with M = ∫Q(∂_z̄P)P d²k, the identity ∫∂_z̄P = 0 and Cauchy Schwarz give T ≥ ‖M‖²/(2π³); it holds in all rows. A second random model (N = 3, a near crossing with Λ² = 1364) is not resolved at L = 320 (lowest eigenvalue of K_small is 3e-3 instead of 0, and (ii) fails by a factor 3); I count it as unresolved, not as evidence either way.

An earlier run at L = 192 with ρ = 0.15 violated (v) and gave T·Λ² = 0.17. That was the discretisation error of T (0.0021 instead of about 0.010), not a counterexample; the table uses parameters that are resolved.

B. Lemma 2 [NUMERICAL, `nband_check.py grad`]: 60 random models, N = 2 to 5, d = 1 and 2, all isolated bands: the largest value of max tr g·2D²/(d²W²) is 0.224 (bound: 1).

C. Lemma P [NUMERICAL, `nband_check.py proj`]: see Section 4.1.

D. Proposition D1 and Theorem D [NUMERICAL, `nband_check.py pencil`, weak]. For affine 3 × 3 pencils on the box [−3, 3]², minimise the share of the wrong chirality in the energy, under the constraints energy ≥ 5, δ = (gap)·Λ/‖B‖ ≥ δ₀, max tr g ≤ 9. Nelder Mead from two starts.

| band | δ₀ | smallest share found | δ at the optimum |
|---|---|---|---|
| lowest | 0.5 | 1.3e-2 | 0.585 |
| lowest | 0.2 | 7.1e-3 | 0.340 |
| middle | 0.5 | 4.0e-5 | 1.02 |
| middle | 0.2 | 2.0e-2 (optimiser stuck; 0 is attained by the explicit pencil with δ = 1.41) | 0.255 |

The explicit pencil of Remark (2) in Section 5.1 gives share 6e-32 for the middle band and 0.154 for the two extremal bands. The optimiser is poor (54 parameters, no gradients), so this only shows the expected asymmetry between middle and extremal bands; it does not measure a lower bound. The table in Section 6.3 is the more informative one: for the lowest band the share does go to zero, and δ goes to zero with it.

E. The conjectured constant [NUMERICAL]: Section 6.2.

## 8. Dependency list

1. Theorem A0: Lemmas 4 and 5, the identities (F1) to (F6), cited (C5), (C9). No hypothesis on N, no band structure.
2. Theorem A: Theorem A0, Lemma 6, cited (C6). Corollary A1 adds Lemmas 1 and 2 and (C3).
3. Theorem C: Corollary A1, Lemma 3, Lemma L (cited (C7)), Lemma P, and Lemma B, which is Step 2 and Lemma 5 of proof_unconditional.md [INHERITED].
4. Theorem D: Corollary A1 (only to get r_j → 0), Lemmas 1 and 3, Proposition D1 (cited (C8)). Corollary D2 adds Theorem A.
5. Nothing depends on a numerical result or on (R).

## 9. Where an error would most likely be

In decreasing order of my own doubt.

1. Lemma B. It is used by reference: I reread Step 2 and Lemma 5 of proof_unconditional.md and listed what they use, but I did not rewrite them for general smooth maps. The claim that the almost everywhere convergence to e_∞ is needed there only for the constant is the point to check. If it failed, Theorem C would fall; Theorems A and D would not.
2. Lemma 6. The bookkeeping of F₋ (it is small in L¹ but not pointwise) and the use of the Sobolev inequality with the exponent q = 4ℒ. The constant c₀ is not computed, and I did not test the inequality T ≥ c₀/(Λ²·log) numerically with a value of c₀, only Theorem A0.
3. Theorem D, Step 3: the passage to the limit when some eigenvalues of A_j diverge, and the claim that the limit of the lowest eigenprojector is the lowest eigenprojector of the compressed pencil with a gap at every κ. The gap at every κ is what allows Proposition D1 to be applied on all of R².
4. Proposition D1, Step 3 and 4: these need the lowest eigenvalue to be simple on the whole plane. A lowest eigenline that is ideal only on an open set, with a crossing elsewhere, is not excluded by this proof (for N = 3 it is excluded by Remark (3)).
5. Lemma 5: the identification of the nonzero spectrum of −∇_z∇_z̄ with that of −∇_z̄∇_z. Check A(ii) supports it to second order in the grid spacing.
6. Lemma P: the Beta(2, N − 2) law and the measure zero statement. Check C supports the first.
7. Orientation conventions ((N3), the sign in (3.2), which of e_z, e_z̄ is the excess). Check A would have shown a sign error as a missing zero mode.
8. Theorem C, Step 2: the choice of Π_j depends on j; the limit uses only that the Π_j lie in the closed set G.

## 10. What remains open

1. (R), that is statement (1) without the logarithm, for bands in which the energy is spread over scales much larger than r. Proven: (1) with the logarithm (Corollary A1) and (1) for gap scale bubbles (Theorem C).
2. The value of c₀, and any explicit constant in Theorem C and in δ(ε, N, d) of Theorem D (all three come from compactness or from an uncomputed Sobolev constant).
3. The sharp constant: liminf T·Λ² ≥ 1/π and liminf T/r² ≥ 2/(πd²) [CONJECTURE].
4. The linear law T ≥ c·D/W for extremal bands of N band models, N ≥ 3 (Section 6.3). Proven: D = o(Wλ) and T·log(1/r)/r² → ∞.
5. A quantitative Theorem D: the example of Section 6.3 suggests share ≳ δ⁴, hence a relation between T and D/(Wλ) for extremal bands. Not attempted.
6. Whether a lowest eigenline of an affine pencil can be ideal on an open set when a crossing exists elsewhere, for N ≥ 4.
7. Bands with |C| ≥ 2, and orbitals at different positions, are not treated.
8. No expert, and no second model, read this file.

## 11. Files

1. `proof_nband.md`: this file.
2. `nband_check.py`: the checks of Section 7 (modes spectral, grad, proj, pencil, ladder).

No existing file was modified.
