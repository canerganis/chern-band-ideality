# Statement (R) without the logarithm: T ≥ c(N)/max tr g, and the sharp asymptotic constant

Date: 2026-11-27. Companion to [proof_nband.md](proof_nband.md) (Theorems A, C, D) and [proof_unconditional.md](proof_unconditional.md) (Theorem U, Step 2 and Lemma 5). Written by a Fable agent in one session. Review record: the plan and the finished text each got one read by the session advisor (a read, not a referee pass); no referee and no second model has read it. No outside expert has read it.

Labels. [PROVEN]: every step is written out below. [INHERITED]: proved in one of the two companion files, used here as stated there. [CITED]: a standard theorem, named, not reproved. [NUMERICAL]: computed, not proven. [CONJECTURE]: believed, not proven. [OPEN]: I do not know.

## 0. Result in short

Setting as in proof_nband.md: P: T² → CP^{N−1} a smooth field of rank one projectors with Chern number C = ±1, T = (1/2π)∫tr g − 1, Λ² = max tr g. New quantity: λ_π(P), the smallest radius ρ such that some disc of radius ρ carries energy ∫tr g = π (half of the minimal energy 2π).

1. **Theorem R** [PROVEN, constant by compactness, one cited regularity theorem]. For every N ≥ 2 there is c_N > 0 such that every smooth P: T² → CP^{N−1} with |C| = 1 satisfies T ≥ c_N·λ_π(P)².
2. **Statement (R) of proof_nband.md Section 6.1 holds** (Corollary R1): T ≥ c_N/Λ², because λ_π ≥ 1/Λ. No logarithm. The constant depends on N; I do not claim that it can be taken independent of N.
3. **Statement (1) holds** (Corollary R2): every isolated band with |C| = 1 of an N band same-position model of range d has T ≥ 2c_N·r²/d².
4. **Extremal bands** (Corollary R3): T/r² → ∞ as r → 0, uniformly in the model, for the lowest or highest band. This is Corollary D2 of proof_nband.md without the logarithm.
5. **Sharp asymptotic constant, Theorem S** [PROVEN, same cited theorem; the case N ≥ 3 has one more delicate step, see Section 10]. Along every sequence of such maps with T_j → 0: liminf T_j/λ_π(P_j)² ≥ 1/(2π) and liminf T_j·Λ_j² ≥ 1/π. Consequently liminf T/r² ≥ 2/(πd²) for bands as r → 0 (Corollary S1). This is the conjecture of proof_nband.md Section 6.2.
6. **How the missing case is handled.** The case left open was a bubble much larger than 1/Λ decorated by features of small energy at the fine scale. The proof never uses C¹ convergence. It uses: weak H¹ convergence at the scale λ_π; the fact that the curvature flux through a disc is fixed modulo 2π by the boundary values (Lemma 1), which rules out loss of energy below the threshold 2π (Lemma 4); uniform convergence on one well chosen circle (Lemma 3); and a count of preimages inside that circle by the argument principle and the area formula (Lemmas 7 and 8). Fine features inside the disc are never looked at. Fine features outside are degree zero pieces and are absorbed by Lemma 5 of proof_unconditional.md.
7. **External dependency.** One theorem is cited and was not opened in this session: Hélein's regularity theorem for weakly harmonic maps from surfaces (H). It is used only to know that the weak limit of the rescaled maps is smooth. Everything else is elementary or inherited.
8. **Not proved here:** an explicit value of c_N; independence of N; the linear law T ≥ c·D/W for extremal bands (proof_nband.md Section 6.3), which this file does not touch.

## 1. Setup, notation, cited facts

(R0) Conventions of proof_nband.md (N1) to (N4). ψ a local unit vector spanning the range of P, Q = 1 − P, z = k_x + i·k_y,

tr g = (1/2)(‖∂_xP‖² + ‖∂_yP‖²) (Hilbert Schmidt norms), e_z = |Q∂_zψ|² = ‖P∂_z̄P‖², e_z̄ = |Q∂_z̄ψ|², tr g = 2(e_z + e_z̄), F = 2(e_z̄ − e_z).

The formula e_z = ‖P∂_z̄P‖² is (F1) of proof_nband.md: P(∂_z̄P)P = 0 and P(∂_z̄P)Q = ψ(Q∂_zψ)†. After the reflection (N3), C = +1, and

∫F = 2π, T = (2/π)∫e_z ≥ 0, ∫tr g = 2π(1 + T).

A map with e_z ≡ 0 is called ideal. tr g·d²k, e_z·d²k and F·d²k are invariant under k ↦ c + λκ (N4). All maps on T² are also regarded as 2π periodic maps on R².

(R1) Energy and the scale λ_π. For a measurable set A, E(P; A) = ∫_A tr g. D_ρ(c) is the open disc of radius ρ around c. For ρ ≤ π it is embedded in T². Put E*(ρ) = max_c E(P; D_ρ(c)) for 0 < ρ ≤ π and

λ_π(P) = min{ρ ∈ (0, π] : E*(ρ) ≥ π}.

**Lemma 0.** [PROVEN] λ_π(P) is well defined, λ_π < π, E*(λ_π) = π, every disc of radius λ_π has energy at most π, and λ_π ≥ 1/Λ.

Proof. E(P; D_ρ(c)) is continuous in (ρ, c) because tr g is bounded, so E* is continuous and nondecreasing, and E*(ρ) ≤ πρ²Λ² → 0 as ρ → 0. The mean over c ∈ T² of E(P; D_π(c)) is (π³/4π²)·2π(1 + T) = (π²/2)(1 + T) > π, so E*(π) > π. Hence the minimum exists, lies in (0, π), and E*(λ_π) = π. Finally π = E*(λ_π) ≤ πλ_π²Λ². ∎

(R2) The coordinate on CP¹. For a two dimensional Hilbert space Π with orthonormal basis (u¹, u²), the coordinate of a line [χ] ⊂ Π is w = ⟨u¹, χ⟩/⟨u², χ⟩ ∈ C ∪ {∞}. For a smooth map n to P(Π) with coordinate w,

e_z(n) = |∂_zw|²/(1 + |w|²)², e_z̄(n) = |∂_z̄w|²/(1 + |w|²)², J := 4(e_z̄(n) − e_z(n)) = 2F(n).

(Check: χ = (w, 1)/(1 + |w|²)^{1/2}; the part of ∂_z(w, 1) = (∂_zw, 0) orthogonal to (w, 1) is ∂_zw·(1, −w̄)/(1 + |w|²), of squared norm |∂_zw|²/(1 + |w|²).) J is the area density of n for the round sphere of area 4π, in the orientation in which a coordinate antiholomorphic in z counts positively. This is (S2) of proof_unconditional.md with e = (2/π)e_z(n). A change of orthonormal basis acts on w by a Möbius map that preserves all three densities. The same formulas hold with v = 1/w.

(R3) Cited facts.

(H) Hélein's theorem. Let 𝒩 ⊂ R^K be a smooth compact submanifold without boundary, U ⊂ R² open, u ∈ H¹(U; R^K) with u(x) ∈ 𝒩 almost everywhere, and ∫_U ⟨∇u, ∇ξ⟩ = 0 for every ξ ∈ H¹₀(U; R^K) ∩ L^∞ with ξ(x) ∈ T_{u(x)}𝒩 almost everywhere (u is weakly harmonic). Then u is smooth. [F. Hélein, Régularité des applications faiblement harmoniques entre une surface et une variété riemannienne, C. R. Acad. Sci. Paris 312 (1991), 591 to 596; also his book Harmonic Maps, Conservation Laws and Moving Frames, Cambridge 2002. Recalled from memory; I could not open the source in this session.]

(C4) Sard's theorem; the area formula ∫_A |det Df| = ∫ #(A ∩ f⁻¹(y)) dy for smooth f between surfaces; Stokes' theorem; for a smooth map of T² to the sphere with ∫J = 4π the preimages of a regular value, counted with the sign of J, add up to +1. [(C4) and (S2) item 1 of proof_unconditional.md.]

(C10) Functional analysis: Rellich's theorem (bounded sequences in H¹ of a disc have subsequences converging weakly in H¹, strongly in L² and almost everywhere); weak lower semicontinuity of u ↦ ∫φ|∇u|² for continuous φ ≥ 0; Arzelà Ascoli; Fatou's lemma; Vitali's convergence theorem; vague compactness of locally bounded sequences of Radon measures, with μ(O) ≤ liminf μ_j(O) for open O, μ(K) ≥ limsup μ_j(K) for compact K, and μ_j(O) → μ(O) for relatively compact open O with μ(∂O) = 0.

(C11) The winding number around 0 of a smooth complex function on a small circle around a nondegenerate zero is the sign of its Jacobian determinant there. Smooth dependence of solutions of linear ordinary differential equations on parameters.

(R4) Inherited statements.

(I1) T > 0 for every smooth P: T² → CP^{N−1} with C = 1. [proof_nband.md, Lemma 4 and the paragraph after it.]

(I2) Lemma L of proof_nband.md: a smooth ideal map Φ: R² → CP^{N−1} with ∫tr g ≤ 2π is constant or Φ(κ) = [a + κ̄b] with a, b independent, and then ∫tr g = 2π. [Uses the removable singularity theorem (C7) there.]

(I3) Lemma P of proof_nband.md: for N ≥ 3 and a two dimensional subspace Π with projection p_Π, if p_Πψ(k) ≠ 0 for all k (written Z_Π = ∅), then n_Π = [p_Πψ] is a smooth map to P(Π) with Chern number 1 and e_z(n_Π) ≤ e_z(P)/|p_Πψ|² pointwise (4.1). Z_Π = ∅ for almost every Π, and ∫ T(n_Π) dμ(Π) ≤ (N − 1)·T(P) (4.2), μ the invariant probability measure on Gr(2, N). For a fixed unit vector ψ, x = |p_Πψ|² has the Beta(2, N − 2) law, with density proportional to x(1 − x)^{N−3}.

(I4) Lemma 5 of proof_unconditional.md. It is restated with its proof as Lemma 6 below.

## 2. The flux through a disc is fixed modulo 2π by the boundary values

**Lemma 1.** [PROVEN, uses (C11)] Let D be an open disc and P, Φ smooth fields of rank one projectors on a neighbourhood of D̄.

(a) There is a smooth unit vector field ψ on D̄ with Pψ = ψ.

(b) For such ψ, the real 1-form a(ψ) = i⟨ψ, dψ⟩ satisfies d a(ψ) = F·dx∧dy. Hence ∫_D F(P) = ∮_{∂D} a(ψ).

(c) Let δ = max_{∂D} ‖P − Φ‖ < 1 (Hilbert Schmidt norm) and L = ∮_{∂D} (‖∂_τP‖ + ‖∂_τΦ‖) ds, ∂_τ the unit tangential derivative. Then

dist( ∫_D F(P) − ∫_D F(Φ), 2πZ ) ≤ δ·L.

Proof. (a) Let x₀ be the centre. For x ∈ D̄ and s ∈ [0, 1] put P_s = P(x₀ + s(x − x₀)) and let U(s) solve U′ = [P_s′, P_s]·U, U(0) = 1. The generator is anti-Hermitian, so U is unitary. With P′ = P′P + PP′ and PP′P = 0 one finds (U†P_sU)′ = U†(P′ − [P′, P]P + P[P′, P])U = U†(P′ − P′P − PP′ + 2PP′P)U = 0, so P_sU(s) = U(s)P_0. Put ψ(x) = U(1)ψ₀ with a unit vector ψ₀ in the range of P(x₀). Then P(x)ψ(x) = ψ(x), |ψ| = 1, and ψ is smooth in x by (C11).

(b) ⟨ψ, dψ⟩ is purely imaginary. d a = i(⟨∂_xψ, ∂_yψ⟩ − ⟨∂_yψ, ∂_xψ⟩)dx∧dy = −2·Im⟨∂_xψ, ∂_yψ⟩ dx∧dy. Split with 1 = P + Q: ⟨∂_xψ|P|∂_yψ⟩ = ⟨∂_xψ, ψ⟩⟨ψ, ∂_yψ⟩ is a product of two imaginary numbers, hence real. So d a = −2·Im⟨∂_xψ|Q|∂_yψ⟩ dx∧dy = F dx∧dy. Stokes gives the second statement.

(c) Let ψ_P, ψ_Φ be frames of P and Φ on D̄ as in (a). On ∂D put t = ⟨ψ_Φ, Pψ_Φ⟩ = tr(PΦ) = 1 − ‖P − Φ‖²/2 ≥ 1 − δ²/2 > 1/2, u = Pψ_Φ and χ = u/|u|, a smooth unit vector field on ∂D in the range of P, |u|² = t. Then ψ_P = e^{iφ}χ on ∂D with a smooth φ: ∂D → R/2πZ, and a(ψ_P) = −dφ + a(χ), so by (b)

∫_D F(P) ∈ ∮_{∂D} a(χ) + 2πZ.

Compute a(χ) = −Im⟨u, du⟩/|u|² (the term from d|u| is real times i and drops out). du = (dP)ψ_Φ + P·dψ_Φ, so ⟨u, du⟩ = ⟨ψ_Φ, P(dP)ψ_Φ⟩ + ⟨Pψ_Φ, dψ_Φ⟩. Since P(dP)P = 0, the first term is e₁ = ⟨ψ_Φ, P(dP)Qψ_Φ⟩. With dψ_Φ = ψ_Φ⟨ψ_Φ, dψ_Φ⟩ + Q_Φdψ_Φ (Q_Φ = 1 − Φ), the second term is t·⟨ψ_Φ, dψ_Φ⟩ + e₂, e₂ = ⟨Q_ΦPψ_Φ, Q_Φdψ_Φ⟩. Therefore

a(χ) = a(ψ_Φ) − Im(e₁ + e₂)/t.

Bounds along ∂D: |Qψ_Φ|² = 1 − t ≤ δ²/2; the operator norm of P(∂_τP)Q = ψ_P(Q∂_τψ_P)† is |Q∂_τψ_P| = ‖∂_τP‖/2^{1/2}; so |e₁| ≤ δ‖∂_τP‖/2. |Q_ΦPψ_Φ|² = t − t² ≤ 1 − t ≤ δ²/2 and |Q_Φ∂_τψ_Φ| = ‖∂_τΦ‖/2^{1/2}; so |e₂| ≤ δ‖∂_τΦ‖/2. With 1/t < 2, |∮a(χ) − ∮a(ψ_Φ)| ≤ δL, and ∮a(ψ_Φ) = ∫_D F(Φ) by (b). ∎

## 3. Weak limits of nearly ideal maps

**Lemma 2 (weak limit).** [PROVEN, uses (H), (C10)] Let U ⊂ R² be open and P_j smooth fields of rank one projectors on U with sup_j E(P_j; U) < ∞. Then a subsequence converges weakly in H¹ on every disc D with D̄ ⊂ U, strongly in L² there, and almost everywhere on U, to a field Φ of rank one projectors with Φ ∈ H¹ of every such disc, and E(Φ; O) ≤ liminf E(P_j; O) for every open O ⊂ U. If in addition ∫_U e_z(P_j) → 0, then Φ is smooth (after a change on a null set) and ideal: e_z(Φ) ≡ 0.

Proof. The entries of P_j are bounded by 1 and ∫_U‖∇P_j‖² = 2E(P_j; U). [patch] Cover U by countably many open discs D_m with D̄_m ⊂ U (rational centres and radii). Rellich on each D_m and a diagonal sequence give weak H¹, strong L² and almost everywhere convergence on every D_m, hence almost everywhere on U; a disc D with D̄ ⊂ U is covered by finitely many D_m, and a finite partition of unity gives weak H¹(D) and strong L²(D) convergence. This gives the subsequence and Φ. The almost everywhere limit of rank one projectors is a rank one projector. Lower semicontinuity is (C10).

Now let ∫_U e_z(P_j) → 0. For a smooth compactly supported matrix valued test function φ,

∫tr(φ·P_j∂_z̄P_j) − ∫tr(φ·Φ∂_z̄Φ) = ∫tr(φ(P_j − Φ)∂_z̄P_j) + ∫tr(φΦ(∂_z̄P_j − ∂_z̄Φ)) → 0,

the first term by Cauchy Schwarz and strong L² convergence, the second by weak convergence. Since ‖P_j∂_z̄P_j‖²_{L²(U)} = ∫_U e_z(P_j) → 0, Φ∂_z̄Φ = 0 almost everywhere. Taking adjoints (Φ is Hermitian), (∂_zΦ)Φ = 0. The product rule holds in H¹ ∩ L^∞, so ∂Φ = (∂Φ)Φ + Φ(∂Φ), which gives

∂_z̄Φ = (∂_z̄Φ)Φ, ∂_zΦ = Φ(∂_zΦ), [Φ, ∂_z̄Φ] = −∂_z̄Φ, [Φ, ∂_zΦ] = ∂_zΦ.

With ∂_x = ∂_z + ∂_z̄ and ∂_y = i(∂_z − ∂_z̄), in the sense of distributions,

∂_x[Φ, ∂_xΦ] + ∂_y[Φ, ∂_yΦ] = 2∂_z[Φ, ∂_z̄Φ] + 2∂_z̄[Φ, ∂_zΦ] = −2∂_z∂_z̄Φ + 2∂_z̄∂_zΦ = 0. (3.1)

This is the weak harmonic map equation. In detail: 𝒩 = {P Hermitian, P² = P, tr P = 1} is a smooth compact submanifold of the real vector space of Hermitian matrices with the Hilbert Schmidt inner product, and T_P𝒩 = {X Hermitian : X = PXQ + QXP}. For such X, [[X, P], P] = X. Let ξ ∈ H¹₀ ∩ L^∞ be tangent along Φ and η = [ξ, Φ] ∈ H¹₀ ∩ L^∞, so ξ = [η, Φ]. Then

∫tr(∇Φ·∇ξ) = ∫tr(∇Φ·[∇η, Φ]) + ∫tr(∇Φ·[η, ∇Φ]) = ∫tr(∇η·[Φ, ∇Φ]) + 0 = 0,

the last step by (3.1) and density of test functions in H¹₀ ([Φ, ∇Φ] ∈ L²). By (H), Φ is smooth. Then Φ∂_z̄Φ is continuous and vanishes almost everywhere, hence everywhere. ∎

**Lemma 3 (one good circle).** [PROVEN, uses (C10)] In the setting of Lemma 2 with Φ smooth, let D̄_{r₂}(x) ⊂ U, 0 < r₁ < r₂, and Z ⊂ (r₁, r₂) a null set. Then there are r ∈ (r₁, r₂) \ Z and a further subsequence along which

P_j → Φ uniformly on ∂D_r(x), and sup_j ∮_{∂D_r(x)} ‖∂_τP_j‖² ds < ∞.

Proof. Let g_j(r) = ∮_{∂D_r(x)} ‖P_j − Φ‖² ds and f_j(r) = ∮_{∂D_r(x)} ‖∂_τP_j‖² ds. Then ∫_{r₁}^{r₂} g_j dr ≤ ‖P_j − Φ‖²_{L²(D_{r₂}(x))} → 0, so along a subsequence g_j(r) → 0 for almost every r. Along it, ∫_{r₁}^{r₂} f_j dr ≤ ∫‖∇P_j‖² ≤ 2 sup E, so by Fatou liminf_j f_j(r) < ∞ for almost every r. Choose r ∉ Z with both properties and a further subsequence with f_j(r) ≤ M. On the circle, ‖P_j(y) − P_j(y′)‖ ≤ (M·ℓ)^{1/2}, ℓ the arc length between y and y′. By Arzelà Ascoli every subsequence has a uniformly convergent subsequence, and its limit is Φ because g_j(r) → 0 and Φ is continuous. So P_j → Φ uniformly on the circle. ∎

**Lemma 4 (no loss of energy below 2π).** [PROVEN, uses Lemmas 1 to 3] Let U ⊂ R² be open, P_j smooth fields of rank one projectors on U with sup_j E(P_j; U) < ∞ and ∫_U e_z(P_j) → 0, converging to the smooth ideal Φ as in Lemma 2, and such that the measures tr g(P_j)d²κ converge vaguely on U to a Radon measure μ. Suppose there are r₀ > 0 and θ < 2π with

E(P_j; D_{r₀}(x)) ≤ θ for all large j and all x with D_{r₀}(x) ⊂ U.

Then μ = tr g(Φ)d²κ on U_{r₀} = {x ∈ U : dist(x, ∂U) > r₀}.

Proof. ν = μ − tr g(Φ)d²κ is a nonnegative measure: for continuous φ ≥ 0 with compact support, ∫φ·tr g(Φ) ≤ liminf ∫φ·tr g(P_j) = ∫φ dμ. Fix x ∈ U_{r₀}. The set Z of radii r with μ(∂D_r(x)) > 0 is countable. By Lemma 3 there are r ∈ (r₀/2, r₀) \ Z and a subsequence with P_j → Φ uniformly on ∂D_r(x) and ∮‖∂_τP_j‖²ds ≤ M. In Lemma 1 (c), δ_j → 0 and L_j ≤ (2πr·M)^{1/2} + ∮‖∂_τΦ‖ds stays bounded, so

Δ_j := ∫_{D_r(x)} F(P_j) − ∫_{D_r(x)} F(Φ) has dist(Δ_j, 2πZ) → 0.

Now ∫_{D_r(x)}F(P_j) = E(P_j; D_r(x)) − 4∫_{D_r(x)}e_z(P_j) lies in [−o(1), θ], and ∫_{D_r(x)}F(Φ) = E(Φ; D_r(x)) lies in [0, θ] by lower semicontinuity. So Δ_j ∈ [−θ − o(1), θ] with θ < 2π, and therefore Δ_j → 0. Hence E(P_j; D_r(x)) → E(Φ; D_r(x)) along the subsequence. Since μ(∂D_r(x)) = 0, also E(P_j; D_r(x)) → μ(D_r(x)). So ν(D_r(x)) = 0. Every point of U_{r₀} has a neighbourhood of ν measure zero, so ν = 0 on U_{r₀}. ∎

Remark. The order of choices matters: the vague limit μ is fixed first, then the radius (which depends on the subsequence), then a further subsequence. The conclusion is about μ and does not depend on the further subsequence.

## 4. The bubble at the scale λ_π

**Proposition 5.** [PROVEN, uses (H) through Lemma 2, (I1), (I2)] Let P_j: T² → CP^{N−1} be smooth with C = 1 and T_j → 0. Let λ_j = λ_π(P_j) and let c_j be a point with E(P_j; D_{λ_j}(c_j)) = π. Then λ_j → 0, and every subsequence has a further subsequence along which:

(i) P̃_j(κ) := P_j(c_j + λ_jκ) converges weakly in H¹ on every disc and almost everywhere on R² to Φ(κ) = [â + κ̄b̂], the projector onto â + κ̄b̂, with orthonormal â, b̂ ∈ C^N;

(ii) tr g(P̃_j)d²κ → tr g(Φ)d²κ = 2(1 + |κ|²)^{−2}d²κ vaguely on R²;

(iii) c_j → k₀, E(P_j; T² \ D_δ(k₀)) → 0 for every δ > 0, and P_j → P_∞ almost everywhere on T², with a constant rank one projector P_∞ = [e_∞];

(iv) liminf λ_j²Λ_j² ≥ 2.

Proof. Facts used throughout: for Rλ_j < π the disc D_{Rλ_j}(c_j) is embedded and by (N4)

E(P̃_j; D_R) ≤ 2π(1 + T_j), ∫_{D_R} e_z(P̃_j) ≤ πT_j/2, E(P̃_j; D_1(x)) = E(P_j; D_{λ_j}(c_j + λ_jx)) ≤ π for all x, E(P̃_j; D̄_1) = π. (4.1)

Step 1, λ_j → 0. Suppose λ_j ≥ λ* > 0 along a subsequence. Work with the periodic maps on U = (−3π, 3π)²: E(P_j; U) = 18π(1 + T_j) and ∫_U e_z(P_j) = 9πT_j/2 → 0. By Lemma 2 a subsequence converges to a smooth ideal Φ, which is 2π periodic, and along a further subsequence the energy measures converge vaguely on U to some μ. Discs of radius r₀ = λ*/2 < λ_j have energy at most π (Lemma 0). By Lemma 4, μ = tr g(Φ)d²k on U_{r₀}, which contains the closed square [−π, π]². The boundary of the square has μ measure zero, so 2π(1 + T_j) = E(P_j; [−π, π)²) → E(Φ; T²). Thus Φ is a smooth map T² → CP^{N−1} with e_z ≡ 0 and ∫F(Φ) = ∫tr g(Φ) = 2π, that is with Chern number 1 and T(Φ) = 0. This contradicts (I1).

Step 2, the limit. Take any subsequence. By (4.1), Lemma 2 on the discs D_R, R = 1, 2, …, and a diagonal sequence, a further subsequence has P̃_j → Φ weakly in H¹ on every disc and almost everywhere, Φ smooth and ideal on R², E(Φ; R²) ≤ 2π, and the measures tr g(P̃_j)d²κ converge vaguely on R² to some μ. By (4.1), Lemma 4 applies on every U = D_R with r₀ = 1 and θ = π. So μ = tr g(Φ)d²κ on R². Since D̄_1 is compact, E(Φ; D̄_1) = μ(D̄_1) ≥ limsup E(P̃_j; D̄_1) = π. So Φ is not constant, and by (I2), Φ = [a + κ̄b] with a, b independent.

Step 3, normal form. Let κ̄_c = −⟨b, a⟩/|b|², a_⊥ = a + κ̄_cb ⊥ b, s = |a_⊥|/|b| > 0, ζ = κ − κ_c. Then a + κ̄b is proportional to v = s·â + ζ̄·b̂ with orthonormal â = a_⊥/|a_⊥|, b̂ = b/|b|, |v|² = s² + |ζ|². The part of ∂_ζ̄v = b̂ orthogonal to v has squared norm s²/|v|², so e_z̄(Φ) = s²/(s² + |ζ|²)², tr g(Φ) = 2e_z̄(Φ) = 2s²/(s² + |κ − κ_c|²)², E(Φ; D_ρ(κ_c)) = 2πρ²/(s² + ρ²).

By (4.1) and (C10), E(Φ; D_1(x)) = μ(D_1(x)) ≤ π for every x, and E(Φ; D_1(0)) = E(Φ; D̄_1(0)) ≥ π. The density is strictly decreasing in |κ − κ_c|, so E(Φ; D_1(x)) < E(Φ; D_1(κ_c)) for x ≠ κ_c (the sets D_1(x) \ D_1(κ_c) and D_1(κ_c) \ D_1(x) have equal area, and the density is smaller on the first than on the second). Hence π ≤ E(Φ; D_1(0)) ≤ E(Φ; D_1(κ_c)) = 2π/(s² + 1) ≤ π. So s = 1 and κ_c = 0. This is (i) and (ii).

Step 4, (iv). tr g(P̃_j)(κ) = λ_j²·tr g(P_j)(c_j + λ_jκ) ≤ λ_j²Λ_j². For continuous φ ≥ 0 with compact support and ∫φ = 1, λ_j²Λ_j² ≥ ∫φ·tr g(P̃_j) → ∫φ·2(1 + |κ|²)^{−2}. The supremum over φ of the right side is 2.

Step 5, (iii). Pass to a subsequence with c_j → k₀. For every R, μ(∂D_R) = 0, so E(P_j; D_{Rλ_j}(c_j)) = E(P̃_j; D_R) → 2πR²/(1 + R²), and E(P_j; T² \ D_{Rλ_j}(c_j)) → 2π/(1 + R²). Given δ > 0, D_{Rλ_j}(c_j) ⊂ D_δ(k₀) for large j, so limsup E(P_j; T² \ D_δ(k₀)) ≤ 2π/(1 + R²) for every R. Apply Lemma 2 (the first part only) on the connected open set T² \ {k₀}, in charts: a subsequence converges almost everywhere to a projector field Φ′ ∈ H¹_loc with E(Φ′; T² \ D̄_δ(k₀)) = 0 for every δ. So ∇Φ′ = 0 and Φ′ is a constant P_∞. ∎

Remarks. (1) Step 1 is the statement that a sequence with T_j → 0 must concentrate. (2) By Step 3 the scale λ_π is exactly the size of the limiting bubble: in the notation (S5) of proof_unconditional.md, |μ| = 1. (3) Nothing is claimed about how P̃_j converges inside discs beyond weak H¹ convergence and convergence of the energy measures. In particular features of size much smaller than λ_j with small energy are allowed.

## 5. The Stokes step from one circle

**Lemma 6 (degree zero pieces).** [INHERITED: Lemma 5 of proof_unconditional.md, proof repeated] Let n: T² → P(Π) be smooth with coordinate w as in (R2), W > 0, and X ⊂ T² a compact surface with smooth boundary such that |w| ≥ W on X, |w| = W on ∂X, and such that for almost every y with |y| > W the preimages of y in X, counted with the sign of J, add up to 0. Then

|∮_{∂X} w dz̄| ≤ 2(1 + W²)·|X|^{1/2}·(∫_X e_z(n) d²k)^{1/2}.

Proof. v = 1/w is smooth on X with |v| ≤ 1/W, and w = W²v̄ on ∂X. So ∮_{∂X} w dz̄ = W²·conj(∮_{∂X} v dz) and ∮_{∂X} v dz = 2i∫_X ∂_z̄v d²k (Stokes, d(v dz) = 2i∂_z̄v dx∧dy). By Cauchy Schwarz |∫_X ∂_z̄v| ≤ |X|^{1/2}(∫_X|∂_z̄v|²)^{1/2}. Now det Dv = |∂_zv|² − |∂_z̄v|² = −(1 + |v|²)²J/4, and by the area formula ∫_X det Dv d²k = ∫_{|y|<1/W} deg(v, X, y) dy, where deg is minus the count signed by J, which is 0 almost everywhere. So ∫_X|∂_z̄v|² = ∫_X|∂_zv|² = ∫_X (1 + |v|²)²e_z(n) ≤ (1 + W⁻²)²∫_X e_z(n). Multiply: 2W²(1 + W⁻²) = 2(1 + W²). ∎

**Lemma 7 (counting inside a disc from the boundary curve).** [PROVEN, uses (C11)] Let w: D̄_R → C ∪ {∞} be a smooth map to the Riemann sphere, finite on ∂D_R, γ = w|∂D_R run counterclockwise, and J as in (R2). For y ∈ C \ γ a regular value let a(y) be the number of points κ ∈ D_R with w(κ) = y, counted with the sign of J(κ). Then for two such values y, y′,

a(y) − a(y′) = ind(γ, y′) − ind(γ, y),

ind the winding number of the plane curve γ.

Proof. h = (w − y)/(w − y′) is a smooth map D̄_R → C ∪ {∞} (w followed by a Möbius map; h = 1 where w = ∞). Its zeros are the finitely many preimages of y, its poles those of y′, all in the open disc. (1/2πi)dh/h is a closed smooth 1-form away from them. By Stokes, (1/2πi)∮_{∂D_R}dh/h is the sum of the winding numbers of h on small circles around the zeros and poles. At a zero κ, Dh(κ) is Dw(κ) followed by multiplication by 1/(y − y′), so by (C11) the winding number is sign det Dw(κ) = −sign J(κ) (det Dw = |∂_zw|² − |∂_z̄w|²). At a pole κ, 1/h = (w − y′)/(w − y) has a nondegenerate zero with winding number sign det Dw(κ), and the winding number of h is minus that: −sign det Dw(κ) = +sign J(κ). So (1/2πi)∮_{∂D_R}dh/h = −a(y) + a(y′). On ∂D_R, w is finite and (1/2πi)∮dh/h = ind(γ, y) − ind(γ, y′). ∎

Check on the model w = A + B/(κ̄ − κ̄₀), |κ₀| < R: it maps D_R antiholomorphically (J > 0) and bijectively onto the complement of a closed round disc S containing A; γ runs once counterclockwise around S (κ̄ − κ̄₀ winds −1 around 0, its inverse +1). So a = 1, ind = 0 outside S and a = 0, ind = 1 inside. The formula reads 1 − 0 = 1 − 0.

**Lemma 8 (Stokes step).** [PROVEN, uses Lemmas 6, 7 and (C4)] Let n_j: T² → P(Π_j) be smooth maps to projective lines with Chern number 1 in the orientation (N3), w_j their coordinates in orthonormal bases of Π_j, and τ_j = T(n_j) = (2/π)∫e_z(n_j) → 0. Let c_j ∈ T², λ_j → 0, A ∈ C, B ∈ C \ {0}, κ₀ ∈ C, R ≥ |κ₀| + 2|B|, and suppose

w_j(c_j + λ_jκ) → w_∞(κ) := A + B/(κ̄ − κ̄₀) uniformly on the circle |κ| = R. (5.1)

Let W₁ ≥ |A| + 1 and W₂ = W₁ + 1. Then for all large j there are a number W_j ∈ [W₁, W₂], a compact surface X_j ⊂ {|w_j| ≥ W_j} with smooth boundary, and an open set Ω_j ⊂ {|w_j| < W_j} disjoint from X_j, such that

2π|B|λ_j·(1 − o(1)) ≤ 2∫_{Ω_j} |∂_zw_j| d²k + 2(1 + W₂²)·|X_j|^{1/2}·(πτ_j/2)^{1/2}. (5.2)

Moreover T² \ (Ω_j ∪ X_j) is the closed disc D̄_{Rλ_j}(c_j). In particular

liminf τ_j/λ_j² ≥ |B|²/(8π(1 + W₂²)²). (5.3)

Proof. Let j be so large that Rλ_j < π, and write B_j = D_{Rλ_j}(c_j), C_j = ∂B_j, ŵ_j(κ) = w_j(c_j + λ_jκ), γ_j = ŵ_j|∂D_R, γ_∞ = w_∞|∂D_R.

Step a, the limit curve. w_∞ maps {|κ| > R} ∪ {∞} onto an open round disc S ∋ A and D_R onto the complement of S̄. S contains {|y − A| < |B|/(R + |κ₀|)} and is contained in {|y − A| < |B|/(R − |κ₀|)} ⊂ {|y − A| < 1/2}. Fix δ ∈ (0, 1/4) smaller than |B|/(2(R + |κ₀|)) and put

I = {y : |y − A| < |B|/(R + |κ₀|) − δ}, O = {y : |y − A| > 1/2 + δ}.

Both have distance at least δ from γ_∞, ind(γ_∞, ·) = 1 on I and 0 on O (the check after Lemma 7). By (5.1), sup|γ_j − γ_∞| < δ for large j, and then γ_j is homotopic to γ_∞ in the complement of any point of I ∪ O. So

ind(γ_j, y′) = 1 for y′ ∈ I, ind(γ_j, y) = 0 for y ∈ O, |ŵ_j| < |A| + 3/4 < W₁ on ∂D_R. (5.4)

Step b, the count inside the disc. For regular values let a_j(y) be the count of Lemma 7 for ŵ_j on D_R and b_j(y) the count, signed by J, of the preimages of y under w_j in T² \ B̄_j. By (C4), a_j(y) + b_j(y) = 1 for almost every y ∈ I ∪ O (no preimage lies on C_j). By Lemma 7 and (5.4), a_j(y) − a_j(y′) = 1 for regular y ∈ O, y′ ∈ I.

The number of preimages with J < 0 is small on average: J ≥ −4e_z(n_j), so by the area formula with the spherical measure dσ = 4d²y/(1 + |y|²)²,

∫ #{k ∈ T² : w_j(k) = y, J(k) < 0} dσ(y) = ∫_{T²} J⁻ d²k ≤ 4∫e_z(n_j) = 2πτ_j → 0.

σ(I) > 0 and σ(O ∩ {|y| > W₂}) > 0 do not depend on j. So for large j there are a regular value y′ ∈ I and a regular value y* ∈ O without any preimage with J < 0. Then a_j(y′) ≥ 0, hence a_j(y) = a_j(y′) + 1 ≥ 1 for every regular y ∈ O; and b_j(y*) ≥ 0, hence a_j(y*) ≤ 1, so a_j(y′) = 0. Conclusion:

a_j(y) = 1 and b_j(y) = 0 for almost every y ∈ O. (5.5)

Step c, the domains. The function s_j = 1/(1 + |w_j|²) is smooth on T². By Sard choose W_j ∈ [W₁, W₂] with 1/(1 + W_j²) a regular value of s_j. Y_j = {|w_j| ≥ W_j} is a compact surface with smooth boundary {|w_j| = W_j}. By (5.4) it does not meet C_j. Put X_j = Y_j \ B̄_j, a union of connected components of Y_j, and Ω_j = T² \ (B̄_j ∪ X_j). On Ω_j, |w_j| < W_j, because every point with |w_j| ≥ W_j lies in Y_j ⊂ B_j ∪ X_j. The boundary of Ω_j is C_j together with ∂X_j, and w_j is smooth and bounded on the closure of Ω_j.

Step d, X_j is a degree zero piece. {|y| > W_j} ⊂ O, since W_j ≥ |A| + 1. For almost every such y the preimages outside B̄_j lie in X_j and their signed count is b_j(y) = 0 by (5.5). Lemma 6 with W = W_j gives

|∮_{∂X_j} w_j dz̄| ≤ 2(1 + W₂²)·|X_j|^{1/2}·(πτ_j/2)^{1/2}.

Step e, Stokes on Ω_j. d(w dz̄) = −2i·∂_zw dx∧dy. With C_j counterclockwise and ∂X_j oriented as the boundary of X_j,

−2i∫_{Ω_j} ∂_zw_j d²k = −∮_{C_j} w_j dz̄ − ∮_{∂X_j} w_j dz̄.

The circle term: ∮_{C_j} w_j dz̄ = λ_j∮_{∂D_R} ŵ_j dκ̄ = λ_j(∮_{∂D_R} w_∞ dκ̄ + o(1)) by (5.1), and ∮_{∂D_R}(A + B/(κ̄ − κ̄₀))dκ̄ = B·conj(∮dκ/(κ − κ₀)) = −2πi·B. So |∮_{C_j}w_jdz̄| = 2π|B|λ_j(1 + o(1)), and with Step d this is (5.2).

Step f, (5.3). On Ω_j, |∂_zw_j| = (1 + |w_j|²)e_z(n_j)^{1/2} ≤ (1 + W₂²)e_z(n_j)^{1/2}, so ∫_{Ω_j}|∂_zw_j| ≤ (1 + W₂²)·2π·(πτ_j/2)^{1/2}. Also |X_j|^{1/2} ≤ 2π. Then (5.2) gives |B|λ_j(1 − o(1)) ≤ 4(1 + W₂²)(πτ_j/2)^{1/2}. ∎

What is different from Step 2 of Theorem U and from Lemma B of proof_nband.md: C¹ convergence on a disc is replaced by uniform convergence on its boundary circle, and the statement "every value in the cap has exactly one preimage in the disc, with positive sign" is replaced by (5.5), which allows any number of preimages as long as the signed count is 1. Nothing is assumed about the map inside the disc.

## 6. Theorem R and statement (1)

**Theorem R.** [PROVEN; constant by compactness; uses (H)] For every N ≥ 2 there is c_N > 0 such that every smooth P: T² → CP^{N−1} with |C| = 1 satisfies

T ≥ c_N·λ_π(P)².

Proof. By (N3) assume C = 1 (the reflection changes neither T nor λ_π). Suppose the statement fails for some N: there are P_j with T_j/λ_j² → 0, λ_j = λ_π(P_j) ≤ π. Then T_j → 0.

Step 1. By Proposition 5, λ_j → 0 and along a subsequence P̃_j → Φ = [â + κ̄b̂] weakly in H¹ on discs and almost everywhere. Let Π₀ = span(â, b̂).

Step 2, projection to a line. If N = 2 put Π_j = C², n_j = P_j, u¹ = â, u² = b̂ for all j; then w_∞ below is 1/κ̄. If N ≥ 3, let G = {Π ∈ Gr(2, N) : |p_Πv|² ≥ |v|²/2 for all v ∈ Π₀}, a closed set containing a neighbourhood of Π₀, of measure m_N > 0 depending only on N. By (I3), ∫_G T(n_{Π,j})dμ ≤ (N − 1)T_j, so there is Π_j ∈ G with Z_{Π_j} = ∅ for P_j and

T(n_j) ≤ (N − 1)T_j/m_N, n_j := n_{Π_j,j}, a smooth map with Chern number 1. (6.1)

Pass to a subsequence with Π_j → Π_∞ ∈ G. Then p_{Π_∞} is injective on Π₀. Let u¹ = p_{Π_∞}â/|p_{Π_∞}â| and u² the unit vector of Π_∞ orthogonal to it (any phase). Then ⟨u², â⟩ = ⟨u², p_{Π_∞}â⟩ = 0 and ⟨u², b̂⟩ ≠ 0 (otherwise p_{Π_∞}b̂ would be parallel to p_{Π_∞}â). Choose orthonormal bases (u¹_j, u²_j) of Π_j converging to (u¹, u²) and let w_j = ⟨u¹_j, ψ_j⟩/⟨u²_j, ψ_j⟩ be the coordinate of n_j. Put

w_∞(κ) = ⟨u¹, â + κ̄b̂⟩/⟨u², â + κ̄b̂⟩ = A + B/κ̄, A = ⟨u¹, b̂⟩/⟨u², b̂⟩, B = |p_{Π_∞}â|/⟨u², b̂⟩ ≠ 0.

Step 3, one good circle. Let R₀ = 2|B|. By Lemma 3 on U = D_{3R₀} with x = 0 there are R ∈ (R₀, 2R₀) and a subsequence with P̃_j → Φ uniformly on ∂D_R. For |κ| = R let ψ_Φ = (â + κ̄b̂)/(1 + R²)^{1/2}. Then P̃_j(κ)ψ_Φ(κ) → ψ_Φ(κ) uniformly, P̃_jψ_Φ spans the range of P̃_j, and

w_j(c_j + λ_jκ) = ⟨u¹_j, P̃_jψ_Φ⟩/⟨u²_j, P̃_jψ_Φ⟩ → ⟨u¹, ψ_Φ⟩/⟨u², ψ_Φ⟩ = w_∞(κ) uniformly on |κ| = R,

because |⟨u², ψ_Φ⟩| = R|⟨u², b̂⟩|/(1 + R²)^{1/2} > 0. This is (5.1) with κ₀ = 0.

Step 4. Lemma 8 with W₁ = |A| + 1 gives liminf T(n_j)/λ_j² ≥ |B|²/(8π(1 + (|A| + 2)²)²) > 0. With (6.1) (read with the factor 1 for N = 2), liminf T_j/λ_j² > 0. Contradiction. ∎

**Corollary R1 (statement (R)).** [PROVEN] Every smooth P: T² → CP^{N−1} with |C| = 1 satisfies T ≥ c_N/Λ², Λ² = max tr g.

Proof. Lemma 0: λ_π ≥ 1/Λ. ∎

**Corollary R2 (statement (1)).** [PROVEN] For every isolated band with |C| = 1 of an N band same-position model of range d,

T ≥ 2c_N·r²/d², r = D/W.

Proof. Λ² ≤ d²/(2r²) by Lemma 2 of proof_nband.md. ∎

**Corollary R3 (extremal bands).** [PROVEN] For the lowest or highest band, isolated with |C| = 1, of N band models of range d: for every M there is r_M(N, d) > 0 such that r ≤ r_M implies T ≥ M·r².

Proof. Otherwise there are extremal bands with r_j → 0 and T_j < M·r_j² → 0. By Theorem D of proof_nband.md, ε_j = r_jΛ_j → 0. By Corollary R1, T_j ≥ c_N/Λ_j² = c_N·r_j²/ε_j², so T_j/r_j² → ∞. ∎

Remarks. (1) Theorem R is stronger than (R) when the bubble is larger than the finest feature: T ≥ c_N·λ_π² with λ_π possibly much larger than 1/Λ. For bands, λ_π ≥ 2^{1/2}r/d always, so Corollary R2 gives the conclusion of Theorem C of proof_nband.md with no hypothesis on where the energy concentrates; Theorem C is no longer needed. (2) c_N is not computed. The proof does give an explicit asymptotic bound (in Step 2, |B|² ≥ 1/2 and |A|² ≤ 2 follow from the definition of G), but Theorem S below is better. (3) The dependence on N enters only through (6.1), and through the fact that the compactness argument is run at fixed N.

## 7. Theorem S: the sharp asymptotic constant

This section is not needed for Section 6.

**Theorem S.** [PROVEN; uses (H); for N ≥ 3 also the selection argument of Step 3] Let N ≥ 2 and let P_j: T² → CP^{N−1} be smooth with |C| = 1 and T_j → 0. Then

liminf T_j/λ_π(P_j)² ≥ 1/(2π) and liminf T_j·Λ_j² ≥ 1/π.

Proof. Assume C = 1. Let ℓ = liminf T_j/λ_j². If ℓ = ∞ then also T_jΛ_j² ≥ T_j/λ_j² → ∞ by Lemma 0, and there is nothing to prove [patch]. Otherwise pass to a subsequence with T_j/λ_j² → ℓ; all further subsequences keep this limit. Take the subsequence of Proposition 5: Φ = [â + κ̄b̂], P_j → P_∞ = [e_∞] almost everywhere on T², e_∞ a unit vector. Π₀ = span(â, b̂).

Step 1, data. A projection datum is a two dimensional subspace Π* (Π* = C² if N = 2) with an orthonormal basis (u¹, u²) such that

(g1) ⟨u², b̂⟩ ≠ 0, (g2) ⟨u², e_∞⟩ ≠ 0, (g3) p_{Π*} is injective on Π₀.

For a datum put κ̄₀ = −⟨u², â⟩/⟨u², b̂⟩, A = ⟨u¹, b̂⟩/⟨u², b̂⟩, B = ⟨u¹, â + κ̄₀b̂⟩/⟨u², b̂⟩, w_bg = ⟨u¹, e_∞⟩/⟨u², e_∞⟩, and

Θ = |B|²·|⟨u², e_∞⟩|⁴/|p_{Π*}e_∞|².

Then ⟨u², â + κ̄b̂⟩ = (κ̄ − κ̄₀)⟨u², b̂⟩, B ≠ 0 by (g3) (p_{Π*}(â + κ̄₀b̂) is not zero and is orthogonal to u²), ⟨u¹, â + κ̄b̂⟩/⟨u², â + κ̄b̂⟩ = A + B/(κ̄ − κ̄₀), and 1 + |w_bg|² = |p_{Π*}e_∞|²/|⟨u², e_∞⟩|².

Claim: ℓ ≥ Θ/(2π) for every projection datum.

Step 2, proof of the claim for N = 2. n_j = P_j, w_j = ⟨u¹, ψ_j⟩/⟨u², ψ_j⟩. As in Step 3 of Theorem R, with R₀ = |κ₀| + 2|B|, there are R ∈ (R₀, 2R₀) and a subsequence with (5.1). Take W₁ = max(|A|, |w_bg|) + 1 in Lemma 8. Almost everywhere on T², w_j → w_bg (the coordinate is continuous at P_∞ by (g2)), and |w_bg| < W₁ ≤ W_j. So the indicator of X_j tends to 0 almost everywhere, |X_j| → 0, the indicator of Ω_j tends to 1 almost everywhere, and by dominated convergence (bound (1 + W₂²)²)

∫_{Ω_j}(1 + |w_j|²)² d²k → 4π²(1 + |w_bg|²)².

In (5.2), ∫_{Ω_j}|∂_zw_j| ≤ (∫e_z(P_j))^{1/2}(∫_{Ω_j}(1 + |w_j|²)²)^{1/2} = (πT_j/2)^{1/2}·2π(1 + |w_bg|²)(1 + o(1)), and the last term is o(T_j^{1/2}). So |B|λ_j(1 − o(1)) ≤ (2πT_j)^{1/2}(1 + |w_bg|²), that is

T_j ≥ (λ_j²/2π)·|B|²/(1 + |w_bg|²)²·(1 − o(1)) = (λ_j²/2π)·Θ·(1 − o(1)),

since |p_{Π*}e_∞| = 1 for N = 2.

Step 3, proof of the claim for N ≥ 3. Fix a datum and η ∈ (0, 1). For ε > 0 let G_ε = {Π ∈ Gr(2, N) : ‖p_Π − p_{Π*}‖ ≤ ε}, of measure μ(G_ε) > 0. For Π ∈ G_ε and small ε let (u¹(Π), u²(Π)) be the Gram Schmidt basis of Π made from p_Πu², p_Πu¹ in this order; it depends continuously on Π and equals (u¹, u²) at Π*. All quantities of Step 1 formed with (Π, u¹(Π), u²(Π)) are continuous in Π ∈ G_ε, and (g1) to (g3) hold on G_ε for small ε. Let W₁ = max(|A|, |w_bg|) + 2, W₂ = W₁ + 1, R₀ = |κ₀| + 2|B| + 1; for small ε these exceed by a margin the corresponding numbers of every Π ∈ G_ε. For a line [ψ] with p_Πψ ≠ 0 let w_Π(ψ) = ⟨u¹(Π), ψ⟩/⟨u²(Π), ψ⟩ and

Ψ(Π, ψ) = min{(1 + |w_Π(ψ)|²)², (1 + W₂²)²}/|p_Πψ|² = min{|p_Πψ|²/|⟨u²(Π), ψ⟩|⁴, (1 + W₂²)²/|p_Πψ|²},

continuous on {(Π, [ψ]) : p_Πψ ≠ 0}. Let I_j(Π) = ∫_{T²}Ψ(Π, ψ_j(k))d²k and Ī_j the mean of I_j over G_ε.

Selection. By (I3) and Markov's inequality the set of Π with T(n_{Π,j}) > K·T_j has measure at most (N − 1)/K, and the set of Π ∈ G_ε with I_j(Π) ≤ (1 + η)Ī_j has measure at least ημ(G_ε)/(1 + η). With K = 2(N − 1)(1 + η)/(ημ(G_ε)) there is Π_j ∈ G_ε with

Z_{Π_j} = ∅ for P_j, T(n_j) ≤ K·T_j, I_j(Π_j) ≤ (1 + η)·Ī_j, n_j := n_{Π_j,j}. (7.1)

Convergence of the means. On T² × G_ε, Ψ(Π, ψ_j(k)) → Ψ(Π, e_∞) almost everywhere (for almost every k, P_j(k) → P_∞, and p_Πe_∞ ≠ 0 on G_ε). The family is uniformly integrable: Ψ ≤ (1 + W₂²)²/|p_Πψ|², and for every unit ψ, ∫|p_Πψ|^{−3}dμ(Π) is the mean of x^{−3/2} under Beta(2, N − 2), a finite number b_N (the density is proportional to x(1 − x)^{N−3}). So the integrals of Ψ^{3/2} over T² × G_ε are bounded by 4π²(1 + W₂²)³b_N. By Vitali,

Ī_j → Ī_ε := 4π²·(mean over G_ε of Ψ(Π, e_∞)), and Ī_ε → 4π²·|p_{Π*}e_∞|²/|⟨u², e_∞⟩|⁴ as ε → 0, (7.2)

the second by continuity (at Π* the minimum is its first entry, (1 + |w_bg|²)²/|p_{Π*}e_∞|², because |w_bg| < W₂).

The Stokes step. Pass to a subsequence with Π_j → Π_ε ∈ G_ε and let A_ε, B_ε, κ_ε, w_ε be the quantities A, B, κ₀, w_bg of Π_ε. The bases (u¹(Π_j), u²(Π_j)) converge to that of Π_ε. As in Step 3 of Theorem R (with Lemma 3 on D_{3R₀}), there are R ∈ (R₀, 2R₀) and a subsequence such that w_j = w_{Π_j}(ψ_j) satisfies (5.1) with (A_ε, B_ε, κ_ε), and R ≥ |κ_ε| + 2|B_ε|, W₁ ≥ max(|A_ε|, |w_ε|) + 1. Lemma 8 applies to n_j. Almost everywhere on T², w_j(k) → w_ε (joint continuity of w_Π(ψ) at (Π_ε, e_∞)), so |X_j| → 0 as in Step 2. By (I3), on Ω_j,

|∂_zw_j| = (1 + |w_j|²)e_z(n_j)^{1/2} ≤ (1 + |w_j|²)|p_{Π_j}ψ_j|^{−1}e_z(P_j)^{1/2} = Ψ(Π_j, ψ_j)^{1/2}e_z(P_j)^{1/2},

because |w_j| < W₂ there. So ∫_{Ω_j}|∂_zw_j| ≤ (πT_j/2)^{1/2}I_j(Π_j)^{1/2} ≤ (πT_j/2)^{1/2}((1 + η)Ī_j)^{1/2}. With τ_j ≤ K·T_j and |X_j| → 0, (5.2) gives

2π|B_ε|λ_j(1 − o(1)) ≤ 2(πT_j/2)^{1/2}((1 + η)Ī_j)^{1/2} + o(T_j^{1/2}), hence ℓ ≥ 2π|B_ε|²/((1 + η)Ī_ε).

Π_ε depends on the subsequence but lies in G_ε, so |B_ε| → |B| as ε → 0. Let ε → 0 and then η → 0 and use (7.2): ℓ ≥ 2π|B|²|⟨u², e_∞⟩|⁴/(4π²|p_{Π*}e_∞|²) = Θ/(2π).

Step 4, choice of the datum. Write e_∞ = x·â + y·b̂ + z·ĉ with a unit vector ĉ ⊥ Π₀ (z = 0 if N = 2), |x|² + |y|² + |z|² = 1.

Case 1, P_∞ = [b̂] (x = z = 0, |y| = 1): the background is the value of the bubble at infinity. Take Π* = Π₀, u¹ = â, u² = b̂. Then κ₀ = 0, A = 0, B = 1, Θ = 1. So ℓ ≥ 1/(2π).

Case 2, x ≠ 0. For t ∈ C take Π* = Π₀, u² = (b̂ − t·â)/(1 + |t|²)^{1/2}, u¹ = (â + t̄·b̂)/(1 + |t|²)^{1/2}. Then ⟨u², â + t̄b̂⟩ = 0, so κ₀ = t, ⟨u², b̂⟩ = (1 + |t|²)^{−1/2}, B = 1 + |t|², ⟨u², e_∞⟩ = (y − t̄x)(1 + |t|²)^{−1/2}, |p_{Π₀}e_∞|² = |x|² + |y|², and Θ = |y − t̄x|⁴/(|x|² + |y|²) → ∞ as |t| → ∞. So ℓ = ∞, which was excluded. This case does not occur.

Case 3, x = 0, z ≠ 0 (only for N ≥ 3). Let f̂ = (â + ĉ)/2^{1/2} and Π* = span(f̂, b̂). Then p_{Π*}â = f̂/2^{1/2}, p_{Π*}b̂ = b̂ (g3), p_{Π*}e_∞ = y·b̂ + (z/2^{1/2})f̂. For t ∈ C take u² = (b̂ − 2^{1/2}t·f̂)/(1 + 2|t|²)^{1/2}, u¹ = (f̂ + 2^{1/2}t̄·b̂)/(1 + 2|t|²)^{1/2}. Then ⟨u², â + t̄b̂⟩ = 0, κ₀ = t, ⟨u², b̂⟩ = (1 + 2|t|²)^{−1/2}, B = (1 + 2|t|²)/2^{1/2}, ⟨u², e_∞⟩ = (y − t̄z)(1 + 2|t|²)^{−1/2}, and Θ = |y − t̄z|⁴/(2|y|² + |z|²) → ∞. This case does not occur either.

So ℓ ≥ 1/(2π) in all cases. Finally T_jΛ_j² = (T_j/λ_j²)(λ_j²Λ_j²), and liminf λ_j²Λ_j² ≥ 2 by Proposition 5 (iv), along every subsequence. ∎

**Corollary S1 (bands, sharp form).** [PROVEN] Fix N ≥ 2, d ≥ 1. For every ε > 0 there is r_ε(N, d) > 0 such that every isolated band with |C| = 1 of an N band same-position model of range d with r ≤ r_ε satisfies T ≥ (2/(πd²) − ε)·r².

Proof. Otherwise there are bands with r_j → 0 and T_j < (2/(πd²) − ε)r_j² → 0. By Theorem S, T_jΛ_j² ≥ 1/π − o(1), and Λ_j² ≤ d²/(2r_j²). So T_j ≥ (2/(πd²))r_j²(1 − o(1)). ∎

**Corollary S2 (structure of nearly ideal maps).** [PROVEN] If T_j → 0 and T_j/λ_π(P_j)² stays bounded, then on a subsequence the background P_∞ of Proposition 5 (iii) equals [b̂], the value at infinity of the bubble [â + κ̄b̂]. (Cases 2 and 3 above.)

Remarks. (1) The constant 1/(2π) is the one of (5.1) in proof_unconditional.md with A(p) = 1 and |μ| = 1, now for arbitrary smooth maps and all N. (2) I do not claim that 1/(2π) or 1/π is attained in the limit. Consistency with inherited numbers: the two band family behind the upper bound limsup T*/r ≤ 31/(48d²) of proof_unconditional.md has T/λ² about 31π/96 = 1.0145 times 1/(2π), if its bubble saturates the Bernstein step there; I did not recompute it. (3) Theorem S says that the far field can lower T/λ_π² at most to 1/(2π), whatever happens at fine scales.

## 8. Literature

All from memory. I could not open any source in this session, and I did not search.

1. Hélein's theorem (H) is the one external analytic input. If one prefers to avoid it: the limit in Lemma 2 satisfies the first order equation Φ∂_z̄Φ = 0, which is stronger than harmonicity, and a direct proof of its regularity (Courant Lebesgue lemma, the isoperimetric inequality for small loops, Morrey's decay lemma) should exist in the literature on pseudoholomorphic curves; I did not write it out.
2. Lemma 4 is a form of the concentration compactness principle in the limit case (P. L. Lions; Brezis and Coron for maps to S²; Sacks and Uhlenbeck for bubbling of harmonic maps). The version here needs no equation for P_j, only ∫e_z → 0, and is proved directly by Lemma 1.
3. Quantitative rigidity for degree one maps from S² or R² to S² (energy excess bounds the squared Ḣ¹ distance to the Möbius maps): Bernand-Mantel, Muratov and Simon; Hirsch and Zemas; Topping; Rupflin; Deng, Sun and Wei for higher degree with a logarithm. These concern a domain on which minimisers exist. On the torus there is no minimiser, and Theorem R says that the excess is at least a constant times the squared bubble size. I do not know a reference that states Theorem R or Theorem S for maps T² → CP^{N−1}. The README cites arXiv 2602.10913 and 2603.25361 second hand; I did not open them and cannot say whether they contain it.

## 8b. Review record and patches

2026-11-27. Refereed by Gemini 4 Neon (extra high effort) through agy, reading only, with the instruction to assume the file is wrong (`out_agy_referee_rigidity.txt`). Verdict: Theorem R, Theorem S for N = 2 and for N ≥ 3, and Corollary R2 proved, no fatal finding; two fixable gaps and four minor points. Patches:

1. Lemma 2, cover: patched in place above.
2. Lemma 2, use of (H). (H) and the computation leading to the weak harmonic map equation are applied on each open disc D with D̄ ⊂ U, where Φ ∈ H¹(D) ∩ L^∞(D), not on U (which may have infinite measure). For ξ ∈ H¹₀(D) ∩ L^∞(D) take ξ_k ∈ C_c^∞(D), uniformly bounded, with ξ_k → ξ in H¹(D) (truncation and mollification). Then [ξ_k, Φ] ∈ H¹₀(D), the Leibniz rule holds for each k, and [ξ_k, Φ] → [ξ, Φ] in H¹(D) by dominated convergence, so η = [ξ, Φ] ∈ H¹₀(D) ∩ L^∞(D) and the identity passes to the limit. The smooth representatives on overlapping discs agree almost everywhere, hence everywhere.
3. Theorem S, Step 3: the Gram Schmidt basis of Π is made from p_Πu¹, p_Πu² in this order, so that it equals (u¹, u²) at Π*.
4. Theorem S, Step 4, Cases 2 and 3: t is restricted to y − t̄x ≠ 0 (Case 2) and y − t̄z ≠ 0 (Case 3), for example |t| > |y/x| and |t| > |y/z|; |t| → ∞ is still allowed.
5. Theorem S, opening: patched in place.
6. Lemma 7: the case y = y′ is trivial (0 = 0); the proof assumes y ≠ y′.

Second referee, 2026-11-28: Codex, same instruction (assume the file is wrong), with access to the scripts. Verdict: Theorem R, Theorem S (N = 2 and N ≥ 3) and Corollary R2 proved, no fatal finding; one gap of wording and five minor points:

7. The word "sharp". Theorem S and Corollary S1 are asymptotic LOWER bounds. That the constants 1/(2π), 1/π and 2/(πd²) are attained in the limit is not proved anywhere in this file; wherever the text says "sharp", read "asymptotic lower bound". (For N = 2 bands the best known family has T/r² far above 2/(πd²).)
8. Lemma 2, patch 2: take an almost everywhere convergent subsequence of ξ_k before using dominated convergence for (ξ_k − ξ)∇Φ.
9. Section 9: the table reports absolute values, so it does not test the sign in Lemma 8, contrary to what the text says. The analytic sign was rechecked by the referee: sgn det Dw = −sgn J.
10. Gram Schmidt order: patch 3 above is the operative one.

Citation status: the referee confirmed that Hélein's interior regularity theorem applies as used (target compact smooth manifold without boundary, finite energy on each disc) and gave the source: F. Hélein, C. R. Acad. Sci. Paris 312 (1991). No outside expert has read it.

Third read, 2026-11-28: the session lead (Fable) read the file line by line and recomputed by hand: the mean in Lemma 0; the identities and the bounds on e₁, e₂ in Lemma 1; the commutator identities, (3.1) and the passage to the tested form in Lemma 2; the interval for Δ_j in Lemma 4; the energy bookkeeping of Proposition 5 (18π, the formula 2πρ²/(s² + ρ²), s = 1 and κ_c = 0); the factor 2(1 + W²) in Lemma 6; the signs in Lemma 7; Steps a to f of Lemma 8 including the value −2πiB of the circle integral and the constant in (5.3); Steps 2 to 4 of Theorem R; in Theorem S the measure count in the selection, the L^{3/2} bound, the arithmetic leading to Θ/(2π), and Θ in the three cases of Step 4. No error found. Step 3 of Theorem S, the step the author doubted most, holds in my reading: ℓ is fixed before Π_j, ε and η are chosen, and the inequality obtained for each fixed ε, η does not depend on the subsequence. Two remarks, neither a gap: (i) for N = 2, Theorem R is contained in Theorem 1.1 (1.9) of Rupflin and Woodward, arXiv 2603.25361 (see proof_Q.md, Remark 5); Theorem S (the value 1/(2π)) and the cases N ≥ 3 are not in that paper as far as I read it. (ii) The limit in Lemma 2 satisfies Φ∂_z̄Φ = 0, so only the regularity of weakly antiholomorphic H¹ maps is needed; (H) is more than enough.

## 9. Numerical checks

None of this is part of a proof. Script `rigidity_check.py`, CPU, modes clean (28 s), ripple (53 s), circle (4 s). Two band maps n = h/|h| with analytic derivatives, periodic trapezoid rule; λ_π by FFT convolution with an anti-aliased disc and bisection; Λ² is the maximum over grid points. The test family has degree −1, so the script works in the reflected orientation of (N3): T, λ_π and Λ² do not depend on it, and in mode circle the script takes whichever of ∂_zw, ∂_z̄w is the small one.

A. Clean bubble family [NUMERICAL, `rigidity_check.py clean`]: h = (ρ sin k_x, ρ sin k_y, (2 − cos k_x − cos k_y)/2 − ρ²). Near k = 0 this is ρ²·B_1(k/2ρ), a bubble of size 2ρ.

| ρ | L | T | λ_π | Λ² | T/λ_π² | T·Λ² | λ_π²Λ² |
|---|---|---|---|---|---|---|---|
| 0.4 | 512 | 0.135441 | 0.81609 | 3.125 | 0.2034 | 0.4233 | 2.081 |
| 0.2 | 512 | 0.032894 | 0.40206 | 12.5 | 0.2035 | 0.4112 | 2.021 |
| 0.2 | 1024 | 0.032894 | 0.40200 | 12.5 | 0.2036 | 0.4112 | 2.020 |
| 0.1 | 1024 | 0.008263 | 0.20027 | 50 | 0.2060 | 0.4131 | 2.005 |
| 0.05 | 1024 | 0.002076 | 0.10001 | 200 | 0.2076 | 0.4152 | 2.000 |
| 0.05 | 2048 | 0.002076 | 0.10004 | 200 | 0.2074 | 0.4152 | 2.002 |
| 0.025 | 2048 | 0.000520 | 0.04999 | 800 | 0.2081 | 0.4161 | 1.999 |

What it tests: λ_π → 2ρ and λ_π²Λ² → 2 (Proposition 5, Steps 3 and 4); T/λ_π² stays above 1/(2π) = 0.1592 and T·Λ² above 1/π = 0.3183 (Theorem S). The family is not extremal: its limit 0.208 is 1.31 times the bound. Off the conformal point (third component (…) − t·ρ² with t = 0.5 and 2 at ρ = 0.1) the map is not close to a bubble and T/λ_π² = 1.94 and 0.60.

B. Bubble with a fine ripple [NUMERICAL, `rigidity_check.py ripple`]. ρ = 0.3 and h₂ += ε·χ(k)·cos(M·k_x), χ a Gaussian of width σ centred on the flank of the bubble at (0.6, 0). This is the regime that was missing: Λ much larger than 1/λ_π.

| ε | M | σ | L | T | λ_π | Λ² | T/λ_π² | T·Λ² | λ_π²Λ² |
|---|---|---|---|---|---|---|---|---|---|
| 0 | | | 1024 | 0.074544 | 0.60677 | 5.56 | 0.2025 | 0.414 | 2.05 |
| 0.01 | 160 | 0.05 | 1024 | 0.088658 | 0.59344 | 20.2 | 0.2517 | 1.79 | 7.1 |
| 0.01 | 160 | 0.05 | 2048 | 0.088658 | 0.59346 | 23.7 | 0.2517 | 2.10 | 8.3 |
| 0.02 | 160 | 0.04 | 2048 | 0.110919 | 0.57062 | 90.1 | 0.3407 | 10.0 | 29.3 |
| 0.02 | 240 | 0.03 | 1024 | 0.120467 | 0.56027 | 197.2 | 0.3838 | 23.8 | 61.9 |
| 0.02 | 240 | 0.03 | 2048 | 0.120377 | 0.56017 | 197.2 | 0.3836 | 23.7 | 61.9 |
| 0.04 | 240 | 0.02 | 1024 | 0.157896 | 0.52355 | 754.9 | 0.5760 | 119.2 | 206.9 |
| 0.04 | 240 | 0.02 | 2048 | 0.157119 | 0.52426 | 754.9 | 0.5716 | 118.6 | 207.5 |

T and λ_π agree between L = 1024 and 2048 to three digits or better (the last row to 0.5 percent). Λ² is a maximum over grid points and moves with the grid for ε = 0.01 (20.2 against 23.7; the same happens for ε = 0.02, M = 160, where L = 1024 gives 76.1 and is not shown); it is a lower bound for the true maximum, which is what the table needs. Reading: the ripple raises Λ² by a factor up to 136 and λ_π²Λ² from 2 to 207, while T/λ_π² only moves from 0.20 to 0.57. So T is governed by λ_π, as Theorem R says, and (R) is far from equality in this regime. The test is not adversarial: a ripple only adds energy of both chiralities. I did not try to minimise T/λ_π² over decorations.

C. The Stokes identity [NUMERICAL, `rigidity_check.py circle`]. For the clean family, coordinate with pole at the image of the bubble centre, W = 2, X empty. Lemma 8 predicts 2|∫_Ω ∂w| → 2π·λ (B = 1 in units of λ = 2ρ) and bounds it by (2πT·∫_Ω(1 + |w|²)²)^{1/2}.

| ρ | L | 2\|∫_Ω ∂w\| | 2πλ | ratio | Cauchy Schwarz bound | ∫_Ω(1 + \|w\|²)²/4π² |
|---|---|---|---|---|---|---|
| 0.2 | 1024 | 2.52213 | 2.51327 | 1.0035 | 3.08619 | 1.167 |
| 0.1 | 2048 | 1.25774 | 1.25664 | 1.0009 | 1.46699 | 1.050 |
| 0.05 | 2048 | 0.62846 | 0.62832 | 1.0002 | 0.72280 | 1.015 |

The circle term and the limit 4π² of the weight (Step 2 of Theorem S) are confirmed on this family. A sign or factor error in (5.2) would show in the ratio column.

Not tested numerically: Lemma 4 on a sequence that actually loses energy, the count (5.5) with extra preimages inside the disc, the case N ≥ 3 of Theorem S.

## 10. Where an error would most likely be

In decreasing order of my own doubt.

1. Theorem S, Step 3 (N ≥ 3). The plane Π_j is chosen for each j to satisfy three conditions at once, the weight |p_Πψ|^{−2} is only integrable (uniformly in L^{3/2}), and the limits j → ∞, ε → 0, η → 0 are taken in this order with a subsequence that depends on ε and η. I believe the order is sound because ℓ is fixed before any of these choices. The continuity in Π of the Gram Schmidt basis and of (A, B, κ₀, w_bg) near Π* is used without an explicit modulus. If this step failed, Theorem S would still hold for N = 2 (Step 2 does not use it), and for N ≥ 3 with a constant depending on N; Theorem R and its corollaries do not depend on it.
2. The citation (H). I state Hélein's theorem from memory for a compact target embedded in a Euclidean space and check the weak harmonic map equation by hand in Lemma 2 (the passage from div[Φ, ∇Φ] = 0 to the tested form, through ξ = [[ξ, Φ], Φ]). If the theorem needed a hypothesis that I have forgotten, the smoothness of the limit Φ would need another argument (see Section 8, item 1). Everything in Sections 4, 6 and 7 depends on Φ being smooth.
3. Lemma 4. The flux argument gives equality of energies only modulo 2π, and the threshold θ < 2π removes the ambiguity. The points to check: Δ_j ∈ [−θ − o(1), θ]; the radius r is chosen outside the countable set where μ charges circles; r and the subsequence depend on x, but the conclusion ν(D_r(x)) = 0 is about the fixed measure μ.
4. Lemma 8, Step b. The count inside the disc is pinned by two facts: the difference of counts between the regions I and O is 1 (Lemma 7, which needs only the boundary curve), and negative counts are impossible on a set of positive measure because ∫J⁻ ≤ 2πτ_j → 0. A sign error in Lemma 7 (a(y) − a(y′) = −1 instead of +1) would give a contradiction in Step b instead of (5.5), so the model check after Lemma 7 matters. The orientation convention is that of (N3): antiholomorphic coordinate, J > 0.
5. Proposition 5, Step 1. The contradiction with (I1) needs the limit to be a smooth map of the torus with ∫F = 2π. That the energy on the fundamental square converges uses that its boundary has μ measure zero, which holds because μ is absolutely continuous near it by Lemma 4.
6. Proposition 5, Step 3: s = 1 and κ_c = 0. This uses both μ(D_1(x)) ≤ π for all x and μ(D̄_1(0)) ≥ π. It is needed for the value of the constant in Theorem S, not for Theorem R.
7. Lemma 1 (c): the bound of the error terms e₁, e₂ and the claim that the phase φ contributes an integer multiple of 2π.
8. Theorem R, Step 3: the coordinate of the projected map is computed from P̃_jψ_Φ. This is legitimate only where P̃_jψ_Φ ≠ 0, which holds on the circle for large j by uniform convergence.
9. The constants c_N come from a contradiction argument. The statement "for every N there is c_N" is what is proved; nothing is known about its size or its dependence on N.

## 11. Dependency list

1. Lemma 0: elementary.
2. Lemma 1: (C11), Stokes.
3. Lemma 2: (C10), cited theorem (H).
4. Lemma 3: (C10).
5. Lemma 4: Lemmas 1, 2, 3.
6. Proposition 5: Lemmas 0, 2, 4; (I1) = T > 0 from proof_nband.md Lemma 4; (I2) = Lemma L of proof_nband.md, which cites the removable singularity theorem.
7. Lemma 6: (I4) = Lemma 5 of proof_unconditional.md, proof repeated here.
8. Lemma 7: (C11), Stokes.
9. Lemma 8: Lemmas 6, 7; (C4).
10. Theorem R: Proposition 5, Lemma 3, Lemma 8; for N ≥ 3 also (I3) = Lemma P of proof_nband.md.
11. Corollaries R1 to R3: Theorem R, Lemma 0; Lemma 2 and Theorem D of proof_nband.md.
12. Theorem S: Proposition 5, Lemma 3, Lemma 8, (I3), Vitali. Corollary S1 adds Lemma 2 of proof_nband.md.
13. Nothing depends on a numerical result, on Theorem A or Theorem C of proof_nband.md, or on Theorem U.

## 12. What remains open

1. An explicit c_N, and whether c_N can be taken independent of N. The asymptotic constant of Theorem S is independent of N, which suggests that it can, but the compactness argument does not give it (for N → ∞ the target is not locally compact and Lemma 2 fails as stated).
2. Whether 1/(2π) in Theorem S is attained in the limit on the square torus, and the sharp constant on other tori. The proof uses the area 4π² of the torus only through the weight in Step 2; for a torus of area 𝒜 the same proof should give 2π/𝒜 in place of 1/(2π), as in Theorem U′ of proof_unconditional.md. Not written out.
3. The linear law T ≥ c·D/W for extremal bands with N ≥ 3 (proof_nband.md Section 6.3). Corollary R3 gives T/r² → ∞ only.
4. |C| ≥ 2 and orbitals at different positions. For |C| ≥ 2 the energy 2π|C| can split into several bubbles and the threshold argument of Lemma 4 must be iterated; not attempted.
5. A self-contained proof of the regularity used from (H).
6. No expert and no second model has read this file.

## 13. Files

1. `proof_rigidity.md`: this file.
2. `rigidity_check.py`: the checks of Section 9 (modes clean, ripple, circle, all).

No existing file was modified.
