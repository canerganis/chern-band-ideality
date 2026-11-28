# Extremal bands: a gap inequality from one circle, the linear law when the partner is separated, and a one estimate reduction of the open case

Date: 2026-11-28. Companion to [proof_nband.md](proof_nband.md) (Theorem D, Section 6.3), [proof_rigidity.md](proof_rigidity.md) (Theorems R, S, Proposition 5, Lemma 3) and [proof_unconditional.md](proof_unconditional.md) (Theorem U). Written by an Opus 5.5 agent (Claude Code subagent) in one session. Review record: one read of the finished text by the session advisor (it rederived (2.1), (E4a), (E4b) and the constants of Theorem E and found no error; its corrections to the numerics and labels are applied below). No referee, no second model and no outside expert has read it.

Labels. [PROVEN]: every step is written out below. [INHERITED]: proved in a companion file, used as stated there. [CITED]: a standard theorem, named, not reproved. [NUMERICAL]: computed, not proven. [CONJECTURE]: believed, with the reason given. [OPEN]: I do not know.

## 0. Result in short

Question (proof_nband.md Section 6.3). N ≥ 3, H(k) Hermitian of range d, the lowest (or highest) band isolated with |C| = 1, T the excess, D its gap, W the total width, r = D/W. Is T ≥ c(N, d)·r?

**Not decided.** What this file adds:

1. **Lemma G, a gap inequality from one circle** [PROVEN, new as far as the companion files go; I did not search the literature]. For the lowest band, any unit vector e, any disc D_ρ(c₀) and any point c in it with t(c) < min over the circle of t, where t(k) = |⟨e, ψ₁(k)⟩|² and the circle minimum is at least 1/2:

   D·(min_∂ t − t(c)) ≤ max_∂ ⟨e, (H − E₂)₊ e⟩ + d²Wρ²/2.

   The proof is three lines of linear algebra (Ky Fan's principle and Bernstein's inequality) and a minimum principle. It uses extremality in one place and is false for middle bands. A version with a cluster of bands {2, …, m} in place of band 2 (Lemma G_m) is also proved.
2. **The quantity a = ⟨e, (H − E₂)₊ e⟩ is exactly the admixture of higher bands weighted by their energy above band 2.** For two bands it vanishes, and Lemma G gives the linear law at once (Corollary E1, weaker constant than Theorem U, not new as a result). On the affine pencil of proof_nband.md Section 6.3, a carries the whole gap: a·Δ ≈ ρ² while D·Δ = 1 [NUMERICAL]. So Lemma G is the local statement that 6.3 says one cannot improve, written as an inequality with one explicit remainder.
3. **Theorem E, the linear law when the partner of the bubble is separated from the rest** [PROVEN, rests on inherited Proposition 5, Lemma 3, Theorem R, Theorem S of proof_rigidity.md]. If for some m ∈ {2, …, N} the bands 2, …, m stay within D/8 of each other (void for m = 2) and E_{m+1} − E_m ≥ ηW (void for m = N), then T ≥ c(N, d, η)·r, and as r → 0, liminf T/r ≥ 1/(2πd²(1 + η⁻²)) for m = 2, ≥ 3/(8πd²(1 + η⁻²)) for 3 ≤ m < N, ≥ 3/(8πd²) for m = N. In particular: **the linear law holds for the lowest band whenever bands 1 and 2 together are separated from band 3 by a fixed fraction of W.**
4. **Corollary E2, where a counterexample must live** [PROVEN]. Along any sequence of extremal bands with T/r → 0, within distance 3λ_π of the bubble centre, band 3 comes within o(W) of band 2 (and, for N = 3, also rises more than D/8 above band 2 somewhere in the same disc). This makes precise the "intermediate band" of 6.3.
5. **Theorem F, reduction to one estimate** [PROVEN]. The linear law for extremal bands follows from the admixture estimate (M): on one circle of radius at most 3λ_π around the bubble, with e the background direction, ⟨e, (H − E₂)₊ e⟩ ≤ C·W·T. The geometric part of the hypothesis is automatic (Lemma H). The weaker estimate with T^q, q ∈ (1/2, 1], gives the intermediate law T ≥ c·r^{1/q}. I could not prove (M) or (M_q) for any q > 0.
6. **Heuristic for (M)** [CONJECTURE]: the admixture of an intermediate band is a second holomorphic bubble in the local germ; cutting it off costs its amplitude squared in T. Numerically, in a three band lattice family built on the 6.3 mechanism, the cost is about 2 to 2.6 times the square of the peak admixture, independent of r and of the distance of the intermediate band, and the intermediate band never lowers T/r [NUMERICAL, Section 7]. No counterexample was found.

## 1. Setup and facts used

(E0) Conventions of proof_nband.md (N1) to (N4). H(k) = Σ_{|R_x|,|R_y| ≤ d} c_R e^{ik·R}, c_{−R} = c_R†, eigenvalues E₁(k) ≤ … ≤ E_N(k), lowest band isolated: D = min_k (E₂ − E₁) > 0. W = max_k E_N − min_k E₁. ψ₁(k) the lowest eigenvector, P(k) its projector. For the highest band replace H by −H; this keeps d, W, D, T and makes it the lowest band. So everything is stated for the lowest band.

For a unit vector e ∈ C^N put

t(k) = |⟨e, ψ₁(k)⟩|², g_e(k) = ⟨e, H(k)e⟩, a(k) = ⟨e, (H(k) − E₂(k))₊ e⟩,

where x₊ = max(x, 0) applied by the spectral theorem. More generally, for m ∈ {2, …, N}, a_m(k) = ⟨e, (H(k) − E_m(k))₊ e⟩ and w_m(k) = E_m(k) − E₂(k) ≥ 0; a = a₂.

(E1) [INHERITED, Lemma 1 of proof_nband.md] ‖∂^αH(k)‖ ≤ d^{|α|}·W/2 for every multi-index α ≠ 0. Hence ‖ΔH(k)‖ ≤ d²W, and for a unit vector u ∈ R², ‖∂_uH‖ ≤ (|u_x| + |u_y|)dW/2 ≤ dW/√2.

(E2) [CITED, Ky Fan's maximum principle] For Hermitian H and 1 ≤ m ≤ N, E₁ + … + E_m = min{tr(ΠH) : Π an orthogonal projector of rank m}, and the minimum is attained at every spectral projector onto eigenvectors of E₁, …, E_m.

(E3) [INHERITED from proof_rigidity.md] For P: T² → CP^{N−1} smooth with |C| = 1: λ_π(P) is the smallest radius of a disc carrying energy ∫tr g = π. Proposition 5: if T_j → 0 and c_j are points with E(P_j; D_{λ_j}(c_j)) = π, λ_j = λ_π(P_j), then λ_j → 0 and on a subsequence P̃_j(κ) = P_j(c_j + λ_jκ) converges weakly in H¹ on discs and almost everywhere on R² to Φ(κ) = projector onto â + κ̄b̂, â ⊥ b̂ unit vectors (after the reflection (N3), which changes none of the quantities used here). Lemma 3: for 0 < R₁ < R₂ there are R ∈ (R₁, R₂) and a further subsequence with P̃_j → Φ uniformly on |κ| = R. Theorem R: T ≥ c_N·λ_π² for every such P. Theorem S: if T_j → 0 then liminf T_j/λ_π(P_j)² ≥ 1/(2π). All four rest on Hélein's regularity theorem as cited there.

(E4) [PROVEN] Two standard facts, proved here.

(a) Minimum principle under touching from above. Let D be an open disc, u continuous on D̄, and suppose that for every x ∈ D there is a C² function v_x on a neighbourhood of x with v_x ≥ u there, v_x(x) = u(x) and Δv_x ≤ 0. Then min_{D̄} u = min_{∂D} u.

Proof. Suppose min_{D̄} u = u(x₀) < min_{∂D} u − 2μ with x₀ ∈ D, μ > 0. Let ρ be the radius and c₀ the centre of D and u_ε = u − ε|k − c₀|² with ερ² < μ. Then min_{D̄} u_ε ≤ u(x₀) < min_{∂D} u − 2μ < min_{∂D} u_ε − μ, so u_ε has a minimum at an interior point x. The function V = v_x − ε|k − c₀|² satisfies V ≥ u_ε near x with equality at x, so V has a local minimum at x and ΔV(x) ≥ 0. But ΔV = Δv_x − 4ε ≤ −4ε < 0. ∎

(b) Derivative of a spectral projector across a gap. Let m < N and suppose E_{m+1}(k) − E_m(k) ≥ γ > 0 for k in an open set. There the projector Π(k) onto the eigenvectors of E₁, …, E_m is smooth and ‖∂_uΠ‖ ≤ ‖∂_uH‖/γ.

Proof. Smoothness: Π = (1/2πi)∮(ζ − H)^{−1}dζ over a contour separating the two groups, locally fixed. Differentiating Π² = Π gives Π(∂Π)Π = 0 and Π⊥(∂Π)Π⊥ = 0, Π⊥ = 1 − Π. Differentiating [H, Π] = 0 and compressing, X := Π⊥(∂Π)Π satisfies AX − XB = C with A = Π⊥(H − μ)Π⊥ on ran Π⊥, B = Π(H − μ)Π on ran Π, C = −Π⊥(∂H)Π, μ = (E_m + E_{m+1})/2, so A ≥ γ/2 and B ≤ −γ/2. The solution is X = ∫₀^∞ e^{−sA}Ce^{sB} ds (differentiate e^{−sA}Ce^{sB} in s and integrate), so ‖X‖ ≤ ∫₀^∞ e^{−sγ}‖C‖ds = ‖C‖/γ. Finally ∂Π = X + X† is block off diagonal, so ‖∂Π‖ = ‖X‖. ∎

## 2. Lemma G: the gap from one circle

**Lemma G_m.** [PROVEN, uses (E1), (E2), (E4a)] Let the lowest band be isolated, m ∈ {2, …, N}, θ ∈ (0, (m − 1)/m], e a unit vector, D_ρ(c₀) an open disc in R² (H regarded as periodic; no embedding in T² is needed), c ∈ D_ρ(c₀), and

τ₁ = t(c), τ₂ = min_{∂D_ρ(c₀)} t, with τ₁ ≤ 1 − θ ≤ τ₂.

Then

(τ₂ − τ₁)·D ≤ θ·w_m(c) + max_{∂D_ρ(c₀)} [(1 − t)w_m + a_m] + d²Wρ²/2. (2.1)

D may be replaced by the smallest value of E₂ − E₁ on {c} ∪ ∂D_ρ(c₀).

For m = 2 (w₂ ≡ 0), and choosing θ = 1 − τ₂ when τ₂ ≥ 1/2:

**Lemma G.** If τ₂ ≥ 1/2 and τ₁ < τ₂, then (τ₂ − τ₁)·D ≤ max_{∂D_ρ(c₀)} a + d²Wρ²/2. (2.2)

Proof. Write S_m = E₁ + … + E_m, Ē = (S_m − E₁)/(m − 1) (the mean of E₂, …, E_m), and

φ = (1 − θ)E₁ + θĒ − g_e = c₁S₁ + c_mS_m − g_e, c₁ = 1 − θm/(m − 1) ≥ 0, c_m = θ/(m − 1) > 0.

Step 1, φ − (d²W/2)|k − c₀|² satisfies the hypothesis of (E4a). Fix x. Let Π₁(x) be the projector onto ψ₁(x) and Π_m(x) a spectral projector onto eigenvectors of E₁(x), …, E_m(x) (any one if E_m(x) = E_{m+1}(x)). Put

v_x(k) = c₁·tr(Π₁(x)H(k)) + c_m·tr(Π_m(x)H(k)) − g_e(k) − (d²W/2)|k − c₀|².

By (E2), tr(Π₁(x)H(k)) ≥ S₁(k) and tr(Π_m(x)H(k)) ≥ S_m(k) for all k, with equality at k = x; since c₁, c_m ≥ 0, v_x ≥ φ − (d²W/2)|k − c₀|² with equality at x. v_x is a trigonometric polynomial plus a quadratic, and by (E1)

Δv_x = c₁tr(Π₁ΔH) + c_mtr(Π_mΔH) − ⟨e, ΔHe⟩ − 2d²W ≤ (c₁ + mc_m)d²W + d²W − 2d²W = 0,

because tr(ΠΔH) ≤ rank(Π)·‖ΔH‖ and c₁ + mc_m = 1. φ is continuous because eigenvalues are.

Step 2, the inner point. Expand e in an eigenbasis at c, coefficients c_i = ⟨ψ_i, e⟩, |c₁|² = t. Since every E_i with i ≥ 2 is at least E₂ (this is where the band is used as the lowest one),

g_e − E₁ = Σ_{i≥2}(E_i − E₁)|c_i|² = (E₂ − E₁)(1 − t) + Σ_{i≥2}(E_i − E₂)|c_i|² ≥ (E₂ − E₁)(1 − t). (2.3)

Also φ = (E₁ − g_e) + θ(Ē − E₁) and Ē − E₁ ≤ (E₂ − E₁) + w_m. At c:

φ(c) ≤ θ(E₂ − E₁) + θw_m − (E₂ − E₁)(1 − τ₁) = −(1 − θ − τ₁)(E₂ − E₁)(c) + θw_m(c) ≤ −(1 − θ − τ₁)D + θw_m(c),

using 1 − θ − τ₁ ≥ 0.

Step 3, the circle. On ∂D_ρ(c₀), by (2.3) and Ē ≥ E₂,

−φ = (E₂ − E₁)(1 − t) + Σ_{i≥2}(E_i − E₂)|c_i|² − θ(Ē − E₁) ≤ (E₂ − E₁)(1 − t − θ) + Σ_{i≥2}(E_i − E₂)|c_i|².

Split the last sum at m. For 2 ≤ i ≤ m, E_i − E₂ ≤ w_m. For i > m, E_i − E₂ = (E_i − E_m) + w_m and Σ_{i>m}(E_i − E_m)|c_i|² = a_m (the terms with i ≤ m in a_m vanish). Since Σ_{i≥2}|c_i|² = 1 − t, the sum is at most (1 − t)w_m + a_m. Since t ≥ τ₂ ≥ 1 − θ and E₂ − E₁ ≥ D, (E₂ − E₁)(1 − t − θ) ≤ −(τ₂ − 1 + θ)D. So

−φ ≤ −(τ₂ − 1 + θ)D + (1 − t)w_m + a_m on ∂D_ρ(c₀).

Step 4. By Step 1 and (E4a), φ(c) − (d²W/2)|c − c₀|² ≥ min_∂ φ − (d²W/2)ρ², so −φ(c) ≤ max_∂(−φ) + d²Wρ²/2. Insert Steps 2 and 3:

(1 − θ − τ₁)D − θw_m(c) ≤ −(τ₂ − 1 + θ)D + max_∂[(1 − t)w_m + a_m] + d²Wρ²/2,

which is (2.1). Only the values of E₂ − E₁ at c and on the circle were used. For (2.2) take m = 2 and θ = 1 − τ₂ ∈ (0, 1/2] if τ₂ < 1; if τ₂ = 1 take θ small and let it tend to 0. ∎

Remarks.

1. Where extremality enters: only (2.3). For a middle band n the same expansion has the terms i < n with E_i − E_n < 0, and (2.3) fails. The literal analogue of (2.2) for a middle band (E₁, E₂ replaced by E_n, E_{n+1}, a by ⟨e, (H − E_{n+1})₊e⟩) is false [PROVEN by direct computation]: for the middle band pencil L = [[0, 0, −q̄], [0, 0, ρ], [−q, ρ, 0]], q = x + iy, of proof_nband.md Section 5.1 Remark 2, ΔL = 0 and nothing lies above band 3, so the analogue would read (τ₂ − τ₁)·ρ ≤ 0; but with e = e₂, c = 0 (middle eigenvector e₁, t = 0) and the circle |q| = R ≥ ρ (middle eigenvector ∝ (ρ, q, 0), t = R²/(ρ² + R²) ≥ 1/2) the left side is positive. At c the analogue of (2.3) fails: g_e − E₂ = 0 while (E₃ − E₂)(1 − t) = ρ.
2. Two bands. a ≡ 0, so (2.2) reads D ≤ d²Wρ²/(2(τ₂ − τ₁)): the gap is bounded by the square of the radius of any circle that separates a point where the band is nearly orthogonal to e from a loop where it is close to e. This is the Bernstein step of Theorem U without the C^∞ blow up.
3. Affine pencils. If H is affine in k, ΔH = 0 and the ρ² term disappears: (τ₂ − τ₁)D ≤ max_∂ a. On the pencil L_Δ of proof_nband.md Section 6.3, with e = e₂, c = 0 and the circle |k| = ρ, the computed values are D = 1/Δ and max_∂ a ≈ ρ²/Δ, and (2.2) holds with a factor 2.4 to spare at ρ = 1.2 [NUMERICAL, Section 7 A]. In that example a is the second order level repulsion from band 3 integrated out to the circle: on the circle the background vector e₂ has a component of size about ρ/Δ in band 3, at energy Δ above band 2. So a is precisely the term through which an intermediate band can make the local gap larger than Wλ², and Lemma G says it is the only one.
4. Without information on a, (2.2) with a ≤ W(1 − t) and a large circle only gives D ≲ dWλ, the gradient bound of Lemma 2 of proof_nband.md.

## 3. Admissible circles exist when T is small

**Lemma H.** [PROVEN, uses (E3)] For every N ≥ 2 there is δ_H(N) > 0 with the following property. Let P: T² → CP^{N−1} be smooth with |C| = 1, T ≤ δ_H, λ = λ_π(P), and c₀ any point with E(P; D_λ(c₀)) = π. Then there are a unit vector e, a radius ρ ∈ [2λ, 3λ] and a point c ∈ D_{λ/2}(c₀) with t(c) ≤ 1/4 and min_{∂D_ρ(c₀)} t ≥ 3/4.

Proof. If not, there are P_j with T_j → 0 and centres c_j for which no (e, ρ, c) works. Apply Proposition 5 to (P_j, c_j): on a subsequence P̃_j → Φ = [â + κ̄b̂] almost everywhere. Lemma 3 with R₁ = 2, R₂ = 3 gives R ∈ (2, 3) and a further subsequence with P̃_j → Φ uniformly on |κ| = R. Take e = b̂ and ρ = Rλ_j. On the circle t = tr(P̃_j(κ)|b̂⟩⟨b̂|) → |⟨b̂, â + κ̄b̂⟩|²/(1 + R²) = R²/(1 + R²) ≥ 4/5 uniformly. Pick κ₀ with |κ₀| < 1/2 at which P̃_j(κ₀) → Φ(κ₀) (almost every κ₀ will do); t(c_j + λ_jκ₀) → |κ₀|²/(1 + |κ₀|²) < 1/5. So for large j the triple (b̂, Rλ_j, c_j + λ_jκ₀) works, a contradiction. ∎

## 4. Theorem E: the linear law when the partner cluster is separated

**Theorem E.** [PROVEN, uses Lemma G_m, (E1), (E4b) and the inherited (E3)] Fix N ≥ 2, d ≥ 1, m ∈ {2, …, N} and η ∈ (0, 1]. Let 𝒞 be the class of extremal isolated bands with |C| = 1 of N band models of range d (stated for the lowest band; for the highest apply it to −H) such that for all k

(i) E_m(k) − E₂(k) ≤ D/8 (void if m = 2),

(ii) E_{m+1}(k) − E_m(k) ≥ ηW (void if m = N).

Then there is c = c(N, d, m, η) > 0 with T ≥ c·r on 𝒞. Moreover, for every sequence in 𝒞 with r_j → 0,

liminf T_j/r_j ≥ 1/(2πd²(1 + η⁻²)) if m = 2 < N; ≥ 3/(8πd²(1 + η⁻²)) if 3 ≤ m < N; ≥ 3/(8πd²) if m = N ≥ 3; ≥ 1/(2πd²) if m = N = 2.

Only the values of H on the closed disc of radius 3λ_π around a bubble centre are used (Corollary E2).

Proof. Put ι = 1 if m < N and ι = 0 if m = N (so the term η⁻² is present only when (ii) is), and ω = 1/8 if m ≥ 3, ω = 0 if m = 2.

Step 0, reduction. Put

C(R, τ) = d²R²(1 + ιη⁻²)/(2(R²/(1 + R²) − τ − ω)),

continuous near (R, τ) = (1, 0) with C(1, 0) = d²(1 + ιη⁻²)/(2(1/2 − ω)), and K = 1/(2πC(1, 0)) = (1/2 − ω)/(πd²(1 + ιη⁻²)). For m = 2 this is 1/(2πd²(1 + ιη⁻²)), for m ≥ 3 it is 3/(8πd²(1 + ιη⁻²)). It suffices to show: for every sequence in 𝒞 with T_j → 0, every 1 < R₁ < R₂ < 3 and every τ ∈ (0, 1/8),

liminf T_j/r_j ≥ 1/(2π·max_{R∈[R₁,R₂]} C(R, τ)), (4.0)

because the right side tends to K as R₂ → 1 and τ → 0. Indeed, if T ≥ c·r failed for every c > 0 there would be bands with T_j/r_j → 0, hence T_j → 0 (r_j ≤ 1), contradicting (4.0). And a sequence with r_j → 0 and liminf T_j/r_j < K has a subsequence with T_j/r_j bounded, hence T_j → 0, to which (4.0) applies.

Fix R₁, R₂, τ. Let T_j → 0, λ_j = λ_π(P_j), c_j a centre with E(P_j; D_{λ_j}(c_j)) = π. Take the subsequence of Proposition 5: λ_j → 0, P̃_j → Φ = [â + κ̄b̂] almost everywhere on R².

Step 1, the vector e_j. If m = N put e_j = b̂. If m < N, let Π_j(k) be the projector onto the eigenvectors of E₁(k), …, E_m(k) of H_j. By (ii), (E4b) and (E1), Π_j is smooth with ‖∂_uΠ_j‖ ≤ (dW_j/√2)/(ηW_j) = d/(√2η), so for |k − c_j| ≤ 3λ_j

‖Π_j(k) − Π_j(c_j)‖ ≤ 3λ_jd/(√2η) → 0. (4.1)

Pass to a subsequence with Π_j(c_j) → Π_∞, a projector of rank m. For almost every κ ∈ D₃, P̃_j(κ) ≤ Π_j(c_j + λ_jκ) (the lowest eigenvector lies in the range of Π_j), so tr(P̃_j(κ)(1 − Π_j(c_j + λ_jκ))) = 0, and by (4.1) and the convergence of P̃_j(κ), tr(Φ(κ)(1 − Π_∞)) = 0. So â + κ̄b̂ ∈ ran Π_∞ for almost every κ ∈ D₃; taking two such κ with different κ̄, b̂ and then â lie in ran Π_∞. Put e_j = Π_j(c_j)b̂/|Π_j(c_j)b̂|; since Π_j(c_j)b̂ → Π_∞b̂ = b̂, e_j is defined for large j and e_j → b̂.

Step 2, the bound on a_m. Let m < N and |k − c_j| ≤ 3λ_j. Since e_j ∈ ran Π_j(c_j), (1 − Π_j(k))e_j = (Π_j(c_j) − Π_j(k))e_j, of norm at most 3λ_jd/(√2η) by (4.1), and more precisely at most |k − c_j|·d/(√2η). By (ii) the eigenvalues E_i with i > m are the ones above E_m, so

a_m(k) = Σ_{i>m}(E_i − E_m)|⟨ψ_i, e_j⟩|² ≤ (E_N − E_m)|(1 − Π_j(k))e_j|² ≤ W_j·|k − c_j|²d²/(2η²).

For m = N, a_N ≡ 0.

Step 3, the circle and the inner point. By Lemma 3 there are R ∈ (R₁, R₂) and a further subsequence with P̃_j → Φ uniformly on |κ| = R. With t_j(k) = |⟨e_j, ψ_{1,j}(k)⟩|² = tr(P_j(k)|e_j⟩⟨e_j|) and e_j → b̂,

τ₂,j := min_{|k − c_j| = Rλ_j} t_j → R²/(1 + R²) > 1/2.

Choose κ₀ with |κ₀|²/(1 + |κ₀|²) < τ at which P̃_j(κ₀) → Φ(κ₀); then τ₁,j := t_j(c_j + λ_jκ₀) → |κ₀|²/(1 + |κ₀|²) < τ.

Step 4, Lemma G_m. For large j, τ₁,j ≤ 1/2 ≤ τ₂,j. Apply Lemma G_m with θ = 1/2 (allowed, since (m − 1)/m ≥ 1/2), c₀ = c_j, ρ = Rλ_j, c = c_j + λ_jκ₀. By (i), θw_m(c) ≤ D_j/16 and (1 − t)w_m ≤ (1/2)(D_j/8) on the circle, so the w terms add up to at most ωD_j. With Step 2,

(τ₂,j − τ₁,j − ω)·D_j ≤ (d²W_jR²λ_j²/2)(1 + ιη⁻²).

For large j the left factor exceeds R²/(1 + R²) − τ − ω ≥ 1/2 − 1/8 − 1/8 > 0 (it tends to R²/(1 + R²) − |κ₀|²/(1 + |κ₀|²) − ω). Hence r_j = D_j/W_j ≤ C(R, τ)·λ_j² ≤ max_{[R₁,R₂]}C(·, τ)·λ_j² for large j.

Step 5. By Theorem S, liminf T_j/λ_j² ≥ 1/(2π). So (4.0) holds along the subsequence. Every subsequence of the original sequence has such a further subsequence, so (4.0) holds for the sequence. ∎

Remark. For the existence of c > 0 (not its value), Theorem R (T ≥ c_Nλ_π²) can replace Theorem S in Step 5; Theorem R is the less delicate of the two in proof_rigidity.md (its Section 10, item 1).

**Corollary E1 (two bands).** [PROVEN; not new as a result] For N = 2, liminf T/r ≥ 1/(2πd²) as r → 0. Theorem U of proof_unconditional.md gives the sharp 2/(πd²), four times more. What is new is only the route: given Theorem S, the two band linear law follows from Lemma G in a few lines, with no blow up of the polynomial.

**Corollary E2 (where a counterexample must live).** [PROVEN] Let N ≥ 3 and let the lowest bands P_j of models H_j (range d) satisfy T_j/r_j → 0. Let c_j be any centres with E(P_j; D_{λ_j}(c_j)) = π, λ_j = λ_π(P_j), and B_j the closed disc of radius 3λ_j around c_j. Then:

1. min_{B_j}(E₃ − E₂)/W_j → 0;
2. for every m ∈ {3, …, N}: for all large j, either max_{B_j}(E_m − E₂) > D_j/8 or min_{B_j}(E_{m+1} − E_m)/W_j is below any prescribed η > 0 (for m = N only the first alternative exists);
3. for N = 3: for all large j there is a point of B_j where E₃ − E₂ > D_j/8, and min_{B_j}(E₃ − E₂) = o(W_j).

Proof. The proof of Theorem E uses (i) and (ii) only on B_j (Step 1 uses (ii) on segments from c_j inside B_j, Step 2 on B_j, Step 4 uses (i) at c and on the circle, both in B_j). If an item failed along a subsequence, that subsequence would satisfy the local hypotheses for some m and η and the proof would give liminf T_j/r_j > 0. Item 1 is m = 2; item 3 combines m = 2 and m = 3. ∎

So any counterexample to the linear law has, within three bubble radii of the bubble, an intermediate band (band 3) that is close to band 2 on the scale W at some point and not close to it on the scale D at some point. This is the picture of proof_nband.md Section 6.3, now as a necessary condition.

## 5. Theorem F: the open case reduces to one estimate

**(M) Admixture estimate.** For given N, d there are δ_M > 0 and C_M < ∞ such that every lowest isolated band with |C| = 1 and T ≤ δ_M admits a unit vector e, a disc D_ρ(c₀) with ρ ≤ 3λ_π and a point c ∈ D_ρ(c₀) such that

t(c) ≤ 1/4, min_{∂D_ρ(c₀)} t ≥ 3/4, max_{∂D_ρ(c₀)} ⟨e, (H − E₂)₊ e⟩ ≤ C_M·W·T.

(M_q), for q ∈ (0, 1]: the same with C_M·W·T^q in the last inequality.

By Lemma H the first two conditions can always be met when T is small; the content of (M) is the third.

**Theorem F.** [PROVEN, uses Lemma G and Theorem R] If (M) holds for (N, d) (for the lowest bands of H and of −H), then every extremal isolated band with |C| = 1 of an N band model of range d satisfies T ≥ c·r with

c = min(δ_M, 1/(2C_M + 9d²/c_N)),

c_N the constant of Theorem R. If (M_q) holds with q ∈ (1/2, 1], then T ≥ c_q·r^{1/q}, an exponent 1/q ∈ [1, 2).

Proof. If T > δ_M then T > δ_M·r. Otherwise take (e, c₀, ρ, c) from (M). Lemma G with τ₂ − τ₁ ≥ 1/2 gives D/2 ≤ C_MWT + d²Wρ²/2 ≤ C_MWT + (9d²/2)Wλ_π² ≤ C_MWT + (9d²/(2c_N))WT by Theorem R. Divide by W/2. For (M_q), with T ≤ δ_M ≤ 1, D/2 ≤ (C_M + 9d²/(2c_N))W·T^q, so r ≤ 2(C_M + 9d²/(2c_N))T^q. ∎

Remarks.

1. (M) is Theorem E's Step 2 with W·λ_π² replaced by W·T. Under the hypotheses of Theorem E it holds with λ_π² in place of T, which is stronger because T ≥ c_Nλ_π².
2. (M) is not known to be necessary for the linear law. It is the natural sufficient condition: by Remark 3 of Section 2, a is the only route by which an intermediate band can enlarge the gap beyond Wλ².
3. A sufficient condition for (M) that involves only eigenvectors: |P_{>E₂}(k)e|² ≤ C_M·T on the circle, where P_{>E₂}(k) is the spectral projector of H(k) onto eigenvalues strictly above E₂(k). Indeed a ≤ (E_N − E₂)|P_{>E₂}e|² ≤ W|P_{>E₂}e|².
4. Nothing better than q = 0 is known: the trivial bound is a ≤ W(1 − t) ≤ W/4 on the circle. I found no argument giving any q > 0 without a hypothesis on the bands above band 2.

## 6. Why (M) should hold [CONJECTURE, heuristic]

The local germ. In the pencil of 6.3 (and in family A of Section 7) the lowest band near the bubble is, to leading order, [−t/(az) : 1 : −Gz] in the basis (e₁, e₂, e₃), with G = c/Δ₃ (c the coupling slope of band 3, Δ₃ its distance). Multiplying by z, this is [−t/a : z : −Gz²], a map of degree two of the Riemann sphere: an inner bubble of size λ (e₁ to e₂) and an outer bubble of size 1/G (e₂ to e₃) with the same chirality. A band with |C| = 1 cannot contain the outer bubble, so the admixture of e₃ must be cut off on some radius ρ₀ < 1/G.

The cost of the cut. For an admixture amplitude α(z) = −Gz on |z| < ρ₀ that has to vanish far away, the wrong chirality energy is at least the Dirichlet minimum of ∫|∂_z̄α|² for the mode e^{iθ} with α = −Gρ₀e^{iθ} on |z| = ρ₀, which is (π/2)G²/∫_{ρ₀}^∞ s^{−3}ds = πG²ρ₀². So the excess grows like the square of the peak admixture A = Gρ₀, independently of the scale. The level repulsion that enlarges the gap acts only inside ρ₀, and it is needed out to the bubble radius, so ρ₀ ≳ λ.

The count. On the bubble circle, a ≈ Δ₃·A(ρ)², with A(ρ) ≈ Gρ the admixture of band 3 in e at radius ρ. So (M) is the statement A(ρ)² ≲ T for ρ ≈ λ_π, which is what the cost estimate says, with room: Δ₃ ≤ W. In addition the hierarchy is forced: band 3 must stay above band 2 at the bubble centre (D < Δ₃), and when the admixture is cut off by the rise of band 3 (Δ₃(k) ≈ Δ₃ + β|k|², β ≤ d²W by Bernstein) or by the turn of the coupling (on the scale c/(d²W) at least), the curvature gained is at most of order A²d²W. Either way the gap gained is paid for in T.

What a proof would need. (a) A quantitative rigidity statement: for a degree one map with small T, the out of plane part of the map relative to the best bubble plane, measured on a circle of radius about λ_π, is O(T^{1/2}). This is a quantitative form of Proposition 5 and Corollary S2 of proof_rigidity.md, which give the qualitative convergence only. (b) A link between that geometric admixture and the eigenvector quantity |P_{>E₂}e| of Remark 3 in Section 5; in the germ above they agree to leading order, but I have no general argument. Neither is attempted here.

## 7. Numerical checks [NUMERICAL]

Script `extremal_check.py`, CPU, two threads, modes pencil (1 s), lemma (49 s), family (86 s), conv (25 s). An earlier version of mode family took 139 s, over the two minute budget; it was cut down before the table below was produced. Lowest band geometry by sum over states with analytic ∂H and the periodic trapezoid rule: for a feature of width λ the quadrature error decays like exp(−cλL), and the table grids have λL ≈ 30. Mode conv recomputes three rows of table C at L/2 and L: T = 0.0016604 and 0.0016564 (ε = 0.004, A = 0), 0.09764574 and 0.09764570 (ε = 0.002, A = 0.3, Δ = 0.03), 0.0137447 and 0.0137400 (ε = 0.002, A = 0.1, Δ = 0.3); the change between λL = 15 and 30 is at most 5e-6, so the table values are converged to well below the digits shown. D and W are refined from the grid by Nelder Mead. Values on circles are computed exactly (720 points), not interpolated.

A. Lemma G on the pencil L_Δ of proof_nband.md 6.3 (mode pencil). e = e₂, c = 0, circle |k| = ρ, D_loc the minimum gap on the closed disc. Since ΔL_Δ = 0, (2.2) reads D_loc(τ₂ − τ₁) ≤ max a.

| Δ | ρ | τ₂ | D_loc·Δ | max a·Δ | D_loc(τ₂ − τ₁)/max a |
|---|---|---|---|---|---|
| 4 | 1.2 | 0.538 | 1.0000 | 1.276 | 0.422 |
| 16 | 1.2 | 0.586 | 1.0000 | 1.427 | 0.411 |
| 64 | 1.2 | 0.590 | 1.0000 | 1.439 | 0.410 |
| 64 | 2.0 | 0.799 | 1.0000 | 3.993 | 0.200 |
| 64 | 3.0 | 0.898 | 1.0000 | 8.962 | 0.100 |

max a·Δ → ρ²: the admixture term is the level repulsion integrated out to the circle, and it carries the gap, as in Remark 3 of Section 2.

B. Lemma G_m on lattice models (mode lemma). Lemma G_m needs only an isolated lowest band, so no Chern number filter is applied. Models: 16 random models for each of (N, d) = (2, 1), (3, 1), (4, 1), (3, 2), and near ideal members of family A below with random perturbations of relative size 0 and 3 percent of ε. e = ψ₁ at a random grid point (five per model; for family A also the background orbital e₂), c the grid minimum of t, circles centred at c, radius scanned; for m = 2 θ = 1 − τ₂, for m = 3 θ = 1/2. Reported: the largest (τ₂ − τ₁)D/RHS over admissible circles (bound: 1).

| models | m | admissible circles | largest ratio |
|---|---|---|---|
| family A, N = 3 | 2 | 36 | 0.122 |
| family A, N = 3 | 3 | 36 | 0.085 |
| random, N = 2, d = 1 | 2 | 24 | 0.048 |
| random, N = 3, d = 1 | 2 and 3 | 1 | 0.007 |
| random, N = 4 and N = 3, d = 2 | 2 and 3 | 0 | none |

The discrete Laplacian of φ (Step 1 of Lemma G_m, θ = 1/2) is at most 0.37·(2d²W) for m = 2 and 0.33·(2d²W) for m = 3 over all models and vectors. Coverage is uneven: for random models with N ≥ 3 the vectors e rarely admit a loop with t ≥ 1/2 around the minimum of t, so the N = 3 evidence (for both m = 2 and m = 3) comes from family A and its perturbations.

C. The level repulsion family (mode family). Family A (range 1):

H = [[−ε + m(k), v z̄, 0], [v z, ε − m(k), g z̄], [0, g z, Δ + m(k)]], z = sin k_x + i sin k_y, m = 2 − cos k_x − cos k_y,

with g = A·(2Δ)^{1/2}, so that g|k|/(Δ + |k|²/2) (the admixture with the dispersion of band 3 alone) peaks at A; with the descent of band 2 included the denominator is about Δ + |k|² and the true peak admixture is about A/√2. A = 0 is a two band bubble with band 3 decoupled. v is optimised for each row.

| ε | A | Δ | T | r | T/r | max a/(W·T) | D/RHS |
|---|---|---|---|---|---|---|---|
| 0.004 | 0 | 0.3 | 1.656e-3 | 9.64e-4 | 1.72 | 0 | 0.118 |
| 0.004 | 0.1 | 0.3 | 1.441e-2 | 9.64e-4 | 14.9 | 0.0013 | 0.120 |
| 0.004 | 0.3 | 0.3 | 1.067e-1 | 9.64e-4 | 110.7 | 0.0014 | 0.133 |
| 0.004 | 0.1 | 0.03 | 1.227e-2 | 9.97e-4 | 12.3 | 0.0012 | 0.123 |
| 0.004 | 0.3 | 0.03 | 9.02e-2 | 9.97e-4 | 90.5 | 0.0015 | 0.119 |
| 0.002 | 0 | 0.3 | 8.31e-4 | 4.82e-4 | 1.72 | 0 | 0.118 |
| 0.002 | 0.1 | 0.3 | 1.374e-2 | 4.82e-4 | 28.5 | 0.0007 | 0.120 |
| 0.002 | 0.3 | 0.3 | 1.070e-1 | 4.82e-4 | 222.0 | 0.0007 | 0.133 |
| 0.002 | 0.1 | 0.03 | 1.254e-2 | 4.98e-4 | 25.2 | 0.0007 | 0.123 |
| 0.002 | 0.3 | 0.03 | 9.77e-2 | 4.98e-4 | 196.0 | 0.0007 | 0.136 |

Reading. The excess caused by the admixture is T − T(A = 0) between 0.98·A² and 1.29·A² in all rows (that is, about 2 to 2.6 times the square of the true peak admixture, against 2 from the one mode count of Section 6), essentially the same for ε = 0.004 and 0.002 and for Δ = 0.3 and 0.03: it does not shrink with r, as the heuristic of Section 6 says. The gap does not grow (r is set by ε). So in this family an intermediate band, near or far, only raises T/r, and (M) holds with a large margin (max a/(W·T) ≤ 0.0015). T/r = 1.72 at A = 0 is above the two band optimum 0.64 because W includes the width of the decoupled band 3. This family is not adversarial: it tests the mechanism of 6.3, not all of model space.

D. Inherited [NUMERICAL, out_tradeoff_N3_d1_C1.json from tradeoff.py, not rerun]: local optimisation of the lowest band of range 1 three band models (from random starts, optimised on a grid L = 48 with random shifts, final T evaluated at L = 192 and compared with L = 96, recorded difference about 1e-11) gave T/r about 0.76 at r = 0.033, 0.76 at r = 0.051 and 0.69 at r = 0.10, above the two band curve (README: 0.595 at r = 0.054). A local optimiser from random starts; it does not show that no better three band model exists.

## 8. Dependencies

1. Lemma G_m and Lemma G: (E1) (Bernstein through Lemma 1 of proof_nband.md), (E2) Ky Fan, (E4a). Elementary; nothing about T, Chern numbers or rigidity.
2. Lemma H: Proposition 5 and Lemma 3 of proof_rigidity.md, hence Hélein's theorem as cited there.
3. Theorem E: Lemma G_m, (E4b), Proposition 5, Lemma 3, Theorem S (for the constants; Theorem R suffices for c > 0).
4. Corollary E2: the proof of Theorem E.
5. Theorem F: Lemma G, Theorem R.
6. Nothing depends on a numerical result or on (M).

## 9. Where an error would most likely be

In decreasing order of my own doubt.

1. Theorem E, Step 1: the claim that ran Π_∞ contains the bubble plane. It uses the almost everywhere convergence of Proposition 5 at points κ of D₃ and the uniform Lipschitz bound (4.1), which needs hypothesis (ii) on the segments from c_j. If the almost everywhere convergence were only along a set of κ of measure zero for some j, the argument would need Egorov; I believe a.e. on R² is what Proposition 5 states.
2. Lemma G_m, Step 3, the bookkeeping of the sum over i ≥ 2 when E_m = E_{m+1} at some point of the circle (then the split at m is not unique). The bound uses only Σ_{i>m}(E_i − E_m)|c_i|² = a_m, which is basis free, and E_i − E₂ ≤ w_m for i ≤ m; both hold for any eigenbasis. The constraint τ₁ ≤ 1 − θ ≤ τ₂ is used twice with opposite signs and is the place to recheck.
3. Lemma G_m, Step 1: the touching functions v_x. At a point where E₂ = E₃ the Ky Fan minimiser is not unique; any choice works because only v_x ≥ φ near x and equality at x are needed.
4. The inherited results: Proposition 5, Lemma 3, Theorems R and S of proof_rigidity.md, including the delicate Step 3 of Theorem S for N ≥ 3 (its Section 10, item 1) and the citation of Hélein's theorem. Theorem E's existence statement survives if only Theorem R holds; its explicit asymptotic constants need Theorem S.
5. Corollary E2, item 2: the order of quantifiers (for every η, for all large j). It is the contrapositive of Theorem E applied to subsequences, with the hypotheses localised to B_j.
6. Section 6 is a heuristic and is labelled so; the computation of the Dirichlet minimum there is for one Fourier mode and an exactly linear admixture.
7. Numerics: for random N ≥ 3 models almost no admissible circles were found, so Lemma G_m for N = 3 (m = 2 and m = 3) was tested essentially on family A and its perturbations only.

## 10. What is open

1. The linear law T ≥ c(N, d)·r for extremal bands with N ≥ 3 in general. Proven here: under separation of the partner cluster (Theorem E); reduced to the single estimate (M) (Theorem F); any counterexample localised (Corollary E2).
2. (M), or (M_q) for any q > 1/2, which would give an intermediate exponent. No q > 0 is proven.
3. Quantitative rigidity of degree one maps T² → CP^{N−1} at the scale λ_π (Section 6 (a)), and the link between geometric admixture and the eigenvector admixture (Section 6 (b)).
4. The constants in Theorem E are not sharp (for N = 2 the method loses a factor 4 against Theorem U).
5. No counterexample was found; the family tested is built on the 6.3 mechanism and is not a search over model space.

## 11. Files

1. `proof_extremal.md`: this file.
2. `extremal_check.py`: the checks of Section 7 (modes pencil, lemma, family, conv). Run as `python extremal_check.py <mode>`.

No existing file was modified.

## Review record and patches (2026-11-28)

Refereed by Gemini 4 Neon through agy, reading only (`out_agy_referee_extremal.txt`). Verdict: Lemma G and Lemma G_m proven, Theorem E proven with its explicit constants, Theorem F proven for (M); two fixable gaps and four minor points. The statements below replace the corresponding ones above.

1. Corollary E2, item 2, quantifier order. Correct statement: for every m ∈ {3, …, N−1} and every η > 0, for all sufficiently large j, either max_{B_j}(E_m − E₂) > D_j/8 or min_{B_j}(E_{m+1} − E_m)/W_j < η; and for m = N, max_{B_j}(E_N − E₂) > D_j/8 for all sufficiently large j. The threshold in j depends on η.
2. Theorem F, the (M_q) claim. Replace δ_M by δ′_M = min(δ_M, 1). If T > δ′_M then T > δ′_M·r^{1/q} because r ≤ 1 and 1/q ≥ 1. If T ≤ δ′_M ≤ 1 then T ≤ T^q and T ≥ (2C_M + 9d²/c_N)^{−1/q}·r^{1/q}. So c_q = min(δ′_M, (2C_M + 9d²/c_N)^{−1/q}).
3. The sentence after Corollary E2 about band 3 leaving the D/8 neighbourhood of band 2 holds for N = 3 only. For N ≥ 4 only some band m ≥ 3 must exceed E₂ + D_j/8 on B_j.
4. Corollary E2 assumes the lowest bands are isolated with |C| = 1. (E4b) is applied on the open disc int(B_j).
5. (E4b): uniqueness of the solution of AY − YB = C follows from the disjoint spectra of A and B, or by differentiating e^{−sA}Xe^{sB} directly.
6. Remark 1 after Theorem F: for m ≥ 3 the comparison with Theorem E also needs the bound w_m ≤ D/8 of its Step 4, not Step 2 alone.

Written by an Opus agent. The session lead has not read the proofs line by line. No outside expert has read the file.

