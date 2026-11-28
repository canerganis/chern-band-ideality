# Extremal bands: the linear law follows from an L² rigidity estimate for maps alone

Date: 2026-11-28. Companion to [proof_extremal.md](proof_extremal.md) (Lemma G, Theorems E, F) and [proof_rigidity.md](proof_rigidity.md) (Proposition 5, Theorem R). Written by the session lead (Fable). Review record: none yet.

Labels as in the companion files: [PROVEN], [INHERITED], [CONJECTURE], [OPEN].

## 0. Result in short

proof_extremal.md reduced the linear law T ≥ c·r for extremal bands (N ≥ 3) to the admixture estimate (M), which mixes the map P with the spectrum of H, and listed two missing pieces: (a) a quantitative rigidity statement for the map, (b) a link between the geometric admixture and the eigenvector admixture. This file removes (b).

**Theorem F′** [PROVEN, uses Theorem R]. If the rigidity estimate (Q) below holds for N, then every extremal isolated band with |C| = 1 of an N band same-position model of range d satisfies T ≥ c(N, d)·r.

(Q) is a statement about smooth maps T² → CP^{N−1} of degree one. No Hamiltonian appears in it. It says: at the bubble scale, a nearly ideal map is within T^{1/2} of a projective line, in L².

The new ingredient is one trigonometric polynomial. For orthonormal â, b̂ put

u(k) = (⟨b̂, H(k)b̂⟩ − ⟨â, H(k)â⟩)/2.

If the lowest eigenvector lies in span(â, b̂) up to an out of plane part of size δ, then u ≤ 3Wδ² wherever the band is close to b̂, and u ≥ D/8 − 5Wδ² wherever it is close to â. The error is quadratic in δ with no threshold in terms of the gap. The mean value property of u and Bernstein's inequality then give D ≲ W(ρ² + mean of δ²). For two bands u is the third component of h and this is the Bernstein step of Theorem U.

## 1. Setup

Conventions (E0), (E1) of proof_extremal.md: H(k) Hermitian N × N of range d, eigenvalues E₁ ≤ … ≤ E_N, lowest band isolated with gap D = min(E₂ − E₁) > 0, W = max E_N − min E₁, r = D/W, ψ₁ the lowest eigenvector, P its projector, T its excess, ‖ΔH(k)‖ ≤ d²W. λ_π(P) and Theorem R (T ≥ c_N λ_π²) are from proof_rigidity.md. ‖·‖ on matrices is the Hilbert Schmidt norm.

A line map is L(k) = projector onto a + conj(k_x + i k_y − z₀)·b with a, b ∈ C^N independent. Its plane is Π_L = span(a, b), its value at infinity is [b].

**(Q) L² rigidity at the bubble scale.** For given N there are δ_Q > 0 and C_Q < ∞ such that for every smooth P: T² → CP^{N−1} with |C| = 1 (orientation (N3)) and T ≤ δ_Q, with λ = λ_π(P) and c* any point with E(P; D_λ(c*)) = π, there is a line map L with

(Q1) ∫_{D_{3.2λ}(c*)} ‖P − L‖² d²k ≤ C_Q·λ²·T,

(Q2) with â, b̂ the orthonormal basis of Π_L for which L = [s λ â + conj(z − z_L) b̂], s > 0: |z_L − c*| ≤ λ/8 and 7/8 ≤ s ≤ 8/7.

(Q2) is not an extra assumption in substance: by Proposition 5 the rescaled maps converge in L² on discs to [â + κ̄ b̂], so any line map satisfying (Q1) along a sequence with T → 0 has normal form parameters converging to z_L = c*, s = 1. It is stated to keep Theorem F′ free of a compactness step. [The claim in this paragraph is not used below.]

## 2. The pointwise lemma

**Lemma 1.** [PROVEN] Let M be a positive semidefinite Hermitian N × N matrix with M ≤ W, ψ a unit vector with Mψ = 0, and suppose M ≥ D(1 − |ψ⟩⟨ψ|). Let Π be a two dimensional subspace with orthonormal basis (â, b̂), η = (1 − p_Π)ψ, δ = |η|, and assume δ² ≤ 1/2. Put t′ = |⟨b̂, ψ⟩|²/(1 − δ²) and v = ⟨b̂, Mb̂⟩ − ⟨â, Mâ⟩. Then

(i) if t′ ≥ 3/4: v ≤ 6Wδ²;

(ii) if t′ ≤ 1/4: v ≥ D/4 − 10Wδ²;

(iii) always |v| ≤ W.

Proof. φ = p_Πψ/(1 − δ²)^{1/2} is a unit vector of Π; let χ be a unit vector of Π orthogonal to φ. Write b̂ = αφ + βχ, so |α|² = t′, |β|² = 1 − t′, and â = e^{iθ}(−β̄φ + ᾱχ). With M_φφ = ⟨φ, Mφ⟩ etc.,

⟨b̂, Mb̂⟩ = t′M_φφ + (1 − t′)M_χχ + 2Re(ᾱβM_φχ), ⟨â, Mâ⟩ = (1 − t′)M_φφ + t′M_χχ − 2Re(ᾱβM_φχ),

v = (2t′ − 1)(M_φφ − M_χχ) + 4Re(ᾱβM_φχ).

Since Mψ = 0 and p_Πψ = ψ − η, M_φφ = ⟨η, Mη⟩/(1 − δ²) ≤ Wδ²/(1 − δ²) ≤ 2Wδ² =: m. By Cauchy Schwarz for the semidefinite form M, |M_φχ| ≤ (M_φφM_χχ)^{1/2} ≤ (mX)^{1/2} with X = M_χχ ≥ 0, and |ᾱβ| ≤ 1/2.

(i) 2t′ − 1 ∈ [1/2, 1]: v ≤ m − X/2 + 2(mX)^{1/2} ≤ m + 2m = 3m, because −X/2 + 2(mX)^{1/2} ≤ 2m.

(ii) 1 − 2t′ ∈ [1/2, 1]: v ≥ X/2 − m − 2(mX)^{1/2} ≥ X/2 − m − X/4 − 4m = X/4 − 5m. And χ ∈ Π is orthogonal to p_Πψ, so ⟨χ, ψ⟩ = ⟨χ, p_Πψ⟩ = 0 and X = ⟨χ, Mχ⟩ ≥ D.

(iii) both diagonal entries lie in [0, W]. ∎

Extremality enters only through M = H − E₁ ≥ D(1 − P), exactly as (2.3) of proof_extremal.md.

## 3. Theorem F′

**Theorem F′.** [PROVEN, uses Lemma 1, the mean value formula, (E1) and inherited Theorem R] Assume (Q) for N. Then every lowest (or highest) isolated band with |C| = 1 of an N band same-position model of range d satisfies

T ≥ c·r, c = min(δ_Q, 1/(2·10⁴·C_Q), 1/(43648·C_Q + 36d²/c_N)) (the numbers are not optimised).

Proof. For the highest band replace H by −H. If T > δ′ := min(δ_Q, 1/(2·10⁴·C_Q)) then T > δ′·r because r ≤ 1. Let T ≤ δ′, λ = λ_π(P), c* a centre with E(P; D_λ(c*)) = π, L the line map of (Q), Π = Π_L with the basis (â, b̂) of (Q2). Translate so that z_L = 0; then |c*| ≤ λ/8.

Step 1, the function. u(k) = (⟨b̂, H(k)b̂⟩ − ⟨â, H(k)â⟩)/2 is a real trigonometric polynomial with |Δu| ≤ ‖ΔH‖ ≤ d²W. For every c and ρ > 0 (H is regarded as periodic on R²), the mean value formula u(c) = mean_{∂D_ρ(c)}u − (1/2π)∫_{D_ρ(c)}log(ρ/|x − c|)Δu d²x gives

u(c) ≤ mean_{∂D_ρ(c)} u + d²Wρ²/4. (3.1)

Since H − E₁(k) differs from H by a multiple of the identity, 2u(k) = v(k), the quantity of Lemma 1 for M = H(k) − E₁(k), ψ = ψ₁(k).

Step 2, good and bad points. Let δ(k) = |(1 − p_Π)ψ₁(k)| and t_L(k) = tr(L(k)|b̂⟩⟨b̂|) = |k|²/(s²λ² + |k|²). Since L(k) ≤ p_Π, δ² = tr(P(1 − p_Π)) = tr((P − L)(1 − p_Π)) ≤ ‖P − L‖, and also δ² ≤ ‖P − L‖²: indeed ‖P − L‖² = 2 − 2tr(PL) ≥ 2 − 2|p_Πψ₁|² = 2δ². [Only δ² ≤ ‖P − L‖²/2 is used.] Moreover |t − t_L| ≤ ‖P − L‖ for t = |⟨b̂, ψ₁⟩|².

Call k bad if ‖P(k) − L(k)‖ ≥ 1/16, good otherwise. At a good point δ² ≤ 1/512, and t′ = t/(1 − δ²) satisfies t_L − 1/16 ≤ t′ ≤ (t_L + 1/16)·(512/511).

Inner disc B = D_{λ/8}(c*) ⊂ D_{λ/4}(0): there t_L ≤ (1/16)/(s² + 1/16) ≤ 1/13 (s ≥ 7/8), so at good points t′ ≤ (1/13 + 1/16)(512/511) < 1/4.

Annulus A = {2.7λ ≤ |k − c*| ≤ 3λ} ⊂ {2.5λ ≤ |k| ≤ 3.2λ}: there t_L ≥ 6.25/(s² + 6.25) ≥ 0.82 (s ≤ 8/7), so at good points t′ ≥ 0.82 − 1/16 > 3/4.

Step 3, averaging. Fix ρ = 2.85λ. Average (3.1) over c ∈ B with the normalised Lebesgue measure. The left side is the mean of u over B. On the right, the mean over c ∈ B of mean_{∂D_ρ(c)}u is the integral of u against a probability density ν supported in {ρ − λ/8 ≤ |k − c*| ≤ ρ + λ/8} ⊂ A, and ν ≤ K₀/λ² with an absolute constant K₀ (ν is the convolution of the normalised indicator of D_{λ/8} with the normalised arc length of the circle of radius ρ; a disc of radius λ/8 meets that circle in an arc of length at most πλ/8, so ν ≤ (πλ/8)/(2πρ·π(λ/8)²) = 4/(πρλ) ≤ 1/(2λ²)). So K₀ = 1/2.

Let I = ∫_{D_{3.2λ}(c*)}‖P − L‖² ≤ C_Qλ²T. The bad set has measure at most 256·I.

Left side, by Lemma 1 (ii), (iii) and 2u = v:

mean_B u ≥ (D/8)(1 − β₁) − 5W·mean_B δ² − (W/2)β₁, β₁ = |bad ∩ B|/|B| ≤ 256·I/(πλ²/64) ≤ 5216·C_Q·T,

mean_B δ² ≤ (I/2)/(πλ²/64) ≤ 11·C_Q·T.

Right side, by Lemma 1 (i), (iii):

∫u dν ≤ 3W∫_{good}δ² dν + (W/2)ν(bad) ≤ 3W·K₀·I/(2λ²) + (W/2)·K₀·256·I/λ² ≤ 65·C_Q·W·T.

Step 4. Insert in (3.1):

(D/8)(1 − 5216·C_QT) ≤ 55·C_QWT + 2608·C_QWT + 65·C_QWT + d²Wρ²/4.

With T ≤ 1/(2·10⁴C_Q) the bracket is at least 1/2. With ρ² ≤ 9λ² ≤ 9T/c_N (Theorem R):

D/16 ≤ 2728·C_Q·W·T + (9d²/(4c_N))·W·T, that is r ≤ (43648·C_Q + 36d²/c_N)·T. ∎

Remarks.

1. (Q) is used only through the integral I over one disc of radius 3.2λ. No pointwise information on P, on the bands above band 2 or on the admixture a of proof_extremal.md is needed. In particular (M) is not needed.
2. With (Q_q): I ≤ C_Qλ²T^q for some q ∈ (1/2, 1], the same proof gives r ≤ C·T^q, the intermediate law T ≥ c·r^{1/q}.
3. Consistency with the pencil of proof_nband.md Section 6.3. There the lowest band near the bubble is [−t/(az) : 1 : −Gz], which is at distance of order Gλ from every line on the bubble scale, so I ≈ (Gλ)²λ², and the gap gained is D ≈ W_loc(Gλ)². Theorem F′ says that this is the only way: gap beyond Wλ² must be paid by distance from lines, squared. (Q) says that distance from lines, squared, must be paid in T.
4. For N = 2 every map lies in the single line CP¹ and (Q) is void in its out of plane part but still asserts closeness to a Möbius map; Theorem U already covers N = 2.

## 4. Status of (Q) [OPEN, with a reason to believe it]

(Q) is a torus version, at the bubble scale and in L², of the quantitative rigidity of degree one harmonic maps (Bernand-Mantel, Muratov, Simon for R² → S² in H¹; I know this second hand). It cannot follow from a local argument: the conic [λ : z : Gz²] is holomorphic on any disc and at distance of order Gλ from lines. What excludes it is global: on the torus the growing holomorphic part Gz of the out of plane coordinate must be cut off, and for a periodic scalar function f, ∫|∂_z f|² = ∫|∂_z̄ f|². So the cut costs as much antiholomorphic energy as the growing part carries, which is of order (Gλ)² already on the annulus next to the bubble.

A proof has to make this precise for maps that converge only weakly at the bubble scale (thin tentacles of small energy are allowed inside and outside the disc). The tools of proof_rigidity.md look sufficient in kind: projections to lines with the averaging bound (I3), one good circle (Lemma 3), signed counting (Lemma 7), degree zero pieces (Lemma 6), and Stokes with the test form w dz̄ (Lemma 8). Lemma 8 extracts one Fourier mode of the coordinate on the circle. (Q) needs the other modes.

## Review record and patches (2026-11-28)

Refereed by Codex (read only, hostile brief, `out_codex_referee_new.txt`). Verdict: Lemma 1 proven; Theorem F′ proven under (Q) with the stated constant; all thresholds, the density bound and the arithmetic rechecked; (Q) open, and the conic deformation is not a counterexample (it reaches the order T^{1/2} exactly). The statements below replace the corresponding ones above.

1. Norms. ‖ΔH‖ ≤ d²W in (E1) and in Step 1 is the operator norm. The Hilbert Schmidt norm is used only for P − L. (|Δu| ≤ ‖ΔH‖_op holds because u is half the difference of two Rayleigh quotients.)
2. The proof uses (Q1) and (Q2), both of which are in the hypothesis. Remark 1 should read: (Q) is used only through I and the normal form bounds (Q2). The bracketed claim that (Q2) follows from (Q1) is correct after possibly lowering δ_Q: normalise the two coefficient vectors of the rescaled line maps jointly and pass to a convergent subsequence; a dependent limit would make the projective limit constant almost everywhere, contradicting (Q1) and the non constant limit of Proposition 5; an independent limit is the same parametrised bubble, so (z_L − c*)/λ → 0 and s → 1.
3. Embedded discs. If 3.2λ ≥ π, Theorem R alone gives T ≥ c_N(π/3.2)² ≥ c_N(π/3.2)²·r, which is stronger than the stated bound; so assume 3.2λ < π in the proof.
4. Section 4, first paragraph: the conic core [1 : κ̄ : εκ̄²] cut off on a fixed rescaled annulus has distance of order ε from lines and T of order ε² + λ², so it attains the order in (Q) when λ ≪ ε. (Q) cannot be improved beyond T^{1/2}.

Second referee, Gemini 4 Neon through agy, reading only (`out_agy_referee_new.txt`). Verdict: no fatal finding; Lemma 1 proven; Theorem F′ correct with trivial fixes, all thresholds, the density bound and the arithmetic rechecked independently; (Q) open and plausible (five families of perturbations tested by hand, none beats T^{1/2}). Further patches:

5. Lemma 1: the hypothesis δ² ≤ 1/2 and the definition of t′ belong to (i) and (ii) only. (iii) holds for every δ, from 0 ≤ M ≤ W, and that is how Step 3 uses it at bad points.
6. Theorem F′ and (Q): (Q) is stated in the orientation (N3), C = +1. If the band has C = −1, first apply the reflection (k_x, k_y) ↦ (k_x, −k_y), which changes none of T, D, W, d, λ_π. In (Q) read 0 < C_Q < ∞.
7. Step 2: delete the unused inequality δ² ≤ ‖P − L‖; only δ² ≤ ‖P − L‖²/2 is used. Step 3: the bound 256·I is for the measure of bad ∩ D_{3.2λ}(c*), which contains B and A.
8. Remark 2, (Q_q): the threshold must be δ′ = min(δ_Q, 1, (2·10⁴C_Q)^{−1/q}), so that T ≤ T^q and 5216·C_QT^q ≤ 1/2.
9. Section 4: in the orientation (N3) ideal maps are holomorphic in z̄, so the conic is [λ : z̄ : Gz̄²]. The header line "Review record: none yet" is superseded by this section.

## 5. Where an error would most likely be

1. Lemma 1: the sign of the cross term in ⟨â, Mâ⟩ and the use of Cauchy Schwarz for M_φχ; the claim ⟨χ, ψ⟩ = 0.
2. Step 2: the numerical thresholds for t′ in B and A, and the inclusion of the support of ν in A and in D_{3.2λ}(c*).
3. Step 3: the density bound for ν.
4. The statement of (Q) itself, in particular whether (Q2) is implied by (Q1) as claimed (not used in the proof).
