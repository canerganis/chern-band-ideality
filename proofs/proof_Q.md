# The rigidity estimate (Q): at the bubble scale a nearly ideal degree one map is within C·T^{1/2} of a line in L²

Date: 2026-11-28. Companion to [proof_extremal_reduction.md](proof_extremal_reduction.md) (statement (Q), Theorem F′) and [proof_rigidity.md](proof_rigidity.md) (Lemma 1, Lemma 3, Proposition 5, Theorem R). Written by a Fable agent (Claude Code subagent) in one session. Review record: none. The session advisor was not available, no referee and no second model has read this file, no outside expert has read it.

Labels. [PROVEN]: every step is written out below. [INHERITED]: proved in a companion file, used as stated there. [CITED]: a standard theorem, named, not reproved. [NUMERICAL]: computed, not proven. [CONJECTURE]: believed, not proven. [OPEN]: I do not know.

## 0. Result in short

1. **Theorem Q** [PROVEN; δ_Q by compactness; rests on the inherited Proposition 5, Lemma 3, Lemma 1 and Theorem R of proof_rigidity.md, hence on Hélein's theorem as cited there]. Statement (Q) of proof_extremal_reduction.md Section 1 holds for every N ≥ 2, with the exponent 1/2 as stated: there are δ_Q(N) > 0 and an absolute constant C_Q (the proof gives C_Q ≤ 2.4·10¹⁸, not optimised, independent of N) such that for every smooth P: T² → CP^{N−1} with C = 1 and T ≤ δ_Q, and every centre c* with E(P; D_λ(c*)) = π, λ = λ_π(P), there is a line map L with (Q1) and (Q2).
2. **Consequence** [PROVEN given Theorem F′ of proof_extremal_reduction.md, which I did not recheck]. T ≥ c(N, d)·r for every extremal isolated band with |C| = 1 of an N band same-position model of range d. This is the linear law of proof_nband.md Section 6.3.
3. **The new tool is one identity** (Lemma A, the weighted flux identity). For a unit vector e, t = |⟨e, ψ⟩|², and a cut off χ(t) that is 1 where the map is far from [e]:

   ∫χ(t)·F + 2∫|χ′(t)|·t³·|⟨y, ∂_z̄y⟩|² = (defect in 2πZ) + 2∫|χ′(t)|·t³·|⟨y, ∂_zy⟩|², y = ψ/⟨e, ψ⟩ − e,

   and the last integrand is at most e_z. When the defect is zero this bounds, by the excess alone, both the flux of every excursion of the map away from [e] ("tentacle") and the antiholomorphic derivative of t in the transition layer. It replaces the degree zero pieces of proof_rigidity.md (Lemma 6 there) and works for every N without projection to a line.
4. **How the proof goes.** (a) Interior, local: the truncated affine chart V = θ(t)·ψ/⟨â, ψ⟩ is a bounded smooth function on the bubble disc with ‖∂_zV‖²_{L²} ≤ K·∫e_z (Lemma B). The Cauchy transform then gives V = h + S with h antiholomorphic and ‖S‖²_{L²} ≲ T, and P is within T^{1/2} of the antiholomorphic curve [h] in L² (Proposition D). This step allows the conic of Section 4 of the reduction file, as it must. (b) Exterior, global: the chart around the value at infinity, V^b = θ(t_b)·ψ/⟨b̂, ψ⟩, is a smooth function on the whole torus with ‖∂_zV^b‖²_{L²} ≲ T outside the bubble disc. Pairing it with the periodic antiholomorphic functions conj(ζ(z − a) − ζ(z)), ζ the Weierstrass zeta function, a in the bubble disc, evaluates the regular part of the curve at a and shows that it is constant up to T^{1/2} (Proposition E and Step 5 of Theorem Q). What is left of [h] is a line. The suggestion in the brief (Weierstrass ℘ and its derivatives) is this with the Taylor coefficients in a taken one at a time; the zeta difference handles all growing modes at once.
5. **Not proved here:** an explicit δ_Q or an explicit constant in the linear law; closeness in H¹; anything for |C| ≥ 2.

## 1. Setup, conventions, facts used

(Q0) Conventions (N1) to (N4) of proof_nband.md and (R0) to (R2) of proof_rigidity.md. P a smooth field of rank one projectors, ψ a local unit vector with Pψ = ψ, Q = 1 − P, z = k_x + i·k_y, e_z = |Q∂_zψ|², e_z̄ = |Q∂_z̄ψ|², tr g = 2(e_z + e_z̄), F = 2(e_z̄ − e_z), C = 1, T = (2/π)∫_{T²}e_z, so ∫_A e_z ≤ πT/2 for every A ⊂ T². ⟨u, v⟩ is linear in v and conjugate linear in u. ‖·‖ on matrices is the Hilbert Schmidt norm. For v ≠ 0, [v] is the projector onto C·v. A function f of κ is called antiholomorphic if ∂_κf = 0, that is if conj(f) is holomorphic; vector valued functions are treated componentwise in a fixed orthonormal basis. The densities e_z d²k, F d²k and, for a function V, |∂_zV|² d²k are unchanged under k = c + λκ.

(Q1′) Two elementary facts about projectors. For nonzero u, v ∈ C^N with angle ∠ between the lines, ‖[u] − [v]‖² = 2 − 2tr([u][v]) = 2 sin²∠ ≤ 2, and |u − v| ≥ dist(v, C·u) = |v| sin∠. Hence

‖[u] − [v]‖ ≤ √2·|u − v|/|v|. (1.1)

(Q2′) The chart around [e]. For a unit vector e put t_e = ⟨e, Pe⟩ = |⟨e, ψ⟩|². On the open set {t_e > 0},

Y_e = Pe/t_e = ψ/⟨e, ψ⟩, y_e = Y_e − e ⊥ e, 1 + |y_e|² = |Y_e|² = 1/t_e, ψ_e = Pe/t_e^{1/2},

and a_e = i⟨ψ_e, dψ_e⟩ is the connection form of the unit frame ψ_e. Y_e and ψ_e do not depend on the choice of ψ. (Pe = ψ⟨ψ, e⟩, so Pe/t = ψ/⟨e, ψ⟩.)

(Q3′) Inherited from proof_rigidity.md. [INHERITED]

(I-1) Lemma 1 (a), (b): on a closed disc a smooth unit frame ψ exists, and for every smooth local unit frame ψ the form a(ψ) = i⟨ψ, dψ⟩ satisfies d a(ψ) = F·dx∧dy.

(I-3) Lemma 3 (one good circle).

(I-5) Proposition 5: if T_j → 0 and E(P_j; D_{λ_j}(c_j)) = π with λ_j = λ_π(P_j), then λ_j → 0 and along a subsequence P̃_j(κ) = P_j(c_j + λ_jκ) → Φ(κ) = [â + κ̄b̂] weakly in H¹ on discs, almost everywhere, and (bounded entries, dominated convergence) strongly in L² on discs, with â, b̂ orthonormal, and tr g(P̃_j)d²κ → tr g(Φ)d²κ = 2(1 + |κ|²)^{−2}d²κ vaguely. Since the limit measure does not charge circles, E(P̃_j; D_R) → E(Φ; D_R) for every R.

(I-R) Theorem R: T ≥ c_N·λ_π(P)².

(I-0) (I1) there: T > 0.

(Q4′) Cited. [CITED; all recalled from memory, no source was opened in this session]

(K1) Cauchy Pompeiu formula: for f ∈ C_c^∞(R²) the function u(κ) = (1/π)∫f(κ′)/conj(κ − κ′) d²κ′ is smooth and ∂_κu = f. [Hörmander, An Introduction to Complex Analysis in Several Variables, Theorems 1.2.1 and 1.2.2, stated there for ∂/∂z̄ and the kernel 1/(π(z − ζ)); take complex conjugates.] Young's inequality ‖g ∗ f‖₂ ≤ ‖g‖₁‖f‖₂.

(K2) For holomorphic functions: Cauchy's theorem and the residue theorem, the mean value property over discs, the maximum principle, Rouché's theorem, the removable singularity theorem.

(K3) The Weierstrass zeta function of the lattice Γ = 2πZ + 2πiZ: ζ(z) = 1/z + Σ_{ω∈Γ∖0}[1/(z − ω) + 1/ω + z/ω²], the series converging absolutely and locally uniformly off Γ; ζ is meromorphic with simple poles of residue 1 exactly at the points of Γ; ζ′ = −℘ and ℘ is Γ periodic, so for every ω ∈ Γ the function ζ(z + ω) − ζ(z) is a constant. [Ahlfors, Complex Analysis, Chapter 7, Section 3; Whittaker and Watson, A Course of Modern Analysis, 20.4.] Consequences used: ζ_r(z) := ζ(z) − 1/z is holomorphic in |z| < 2π, and for every a the function g_a(z) = ζ(z − a) − ζ(z) is Γ periodic.

(K4) Stokes' theorem on compact surfaces with smooth boundary. In the form used: d(Ψ dz̄) = −2i·∂_zΨ dx∧dy, so ∫_A ∂_zΨ dx dy = (i/2)∮_{∂A}Ψ dz̄.

## 2. Formulas in the chart

**Lemma 0 (chart formulas).** [PROVEN] Let P be smooth near a point with t = t_e > 0, ψ a local unit frame, s = ⟨e, ψ⟩, Y = Y_e, y = y_e, and

p = ⟨y, ∂_z̄y⟩, q = ⟨y, ∂_zy⟩.

Then

(2.1) ∂_zY = Q∂_zψ/s − ψ·⟨e, Q∂_zψ⟩/s², and |∂_zy|² = |∂_zY|² ≤ e_z/t²;

(2.2) q = −⟨e, Q∂_zψ⟩/(s̄·s²), so t³|q|² ≤ (1 − t)·e_z ≤ e_z;

(2.3) ∂_zt = −t²(p̄ + q);

(2.4) a_e = −t·Im⟨y, dy⟩;

(2.5) dt∧a_e = −2t³(|p|² − |q|²) dx∧dy.

Proof. (2.1) ∂_zψ = ψ⟨ψ, ∂_zψ⟩ + Q∂_zψ and ∂_zs = ⟨e, ∂_zψ⟩ = s⟨ψ, ∂_zψ⟩ + ⟨e, Q∂_zψ⟩. So ∂_z(ψ/s) = ∂_zψ/s − ψ∂_zs/s² = Q∂_zψ/s − ψ⟨e, Q∂_zψ⟩/s²; the terms with ⟨ψ, ∂_zψ⟩ cancel. The two terms are orthogonal (Q∂_zψ ⊥ ψ), and |⟨e, Q∂_zψ⟩| = |⟨Qe, Q∂_zψ⟩| ≤ |Qe|·e_z^{1/2} with |Qe|² = 1 − t. So |∂_zY|² = e_z/t + |⟨e, Q∂_zψ⟩|²/t² ≤ e_z/t + (1 − t)e_z/t² = e_z/t².

(2.2) ⟨e, y⟩ = 0 gives ⟨e, ∂_zy⟩ = 0, so q = ⟨Y − e, ∂_zY⟩ = ⟨Y, ∂_zY⟩ = ⟨ψ/s, −ψ⟨e, Q∂_zψ⟩/s²⟩ = −⟨e, Q∂_zψ⟩/(s̄s²). Then |q|² = |⟨e, Q∂_zψ⟩|²/t³ ≤ (1 − t)e_z/t³.

(2.3) t = 1/(1 + |y|²), so ∂_zt = −t²∂_z⟨y, y⟩ = −t²(⟨∂_z̄y, y⟩ + ⟨y, ∂_zy⟩) = −t²(p̄ + q). (The inner product is conjugate linear in its first argument, so ∂_z falls on it as ∂_z̄.)

(2.4) ψ_e = Y/|Y|. ⟨ψ_e, dψ_e⟩ = ⟨Y, dY⟩/|Y|² + |Y|·d(1/|Y|). The left side is purely imaginary and the last term is real, so ⟨ψ_e, dψ_e⟩ = i·Im⟨Y, dY⟩/|Y|² = i·t·Im⟨y, dy⟩ (⟨Y, dY⟩ = ⟨e + y, dy⟩ = ⟨y, dy⟩). Multiply by i.

(2.5) By (2.3) and its conjugate, dt = −t²(A dz + Ā dz̄) with A = p̄ + q. Also ⟨y, dy⟩ = q dz + p dz̄, so Im⟨y, dy⟩ = B dz + B̄ dz̄ with B = (q − p̄)/(2i). For real forms, (A dz + Ā dz̄)∧(B dz + B̄ dz̄) = (AB̄ − ĀB) dz∧dz̄ = 2i·Im(AB̄)·(−2i) dx∧dy = 4·Im(AB̄) dx∧dy. Now AB̄ = (p̄ + q)(p − q̄)/(2i) = (|p|² − |q|² + (pq − conj(pq)))/(2i), and pq − conj(pq) is imaginary, so Im(AB̄) = −(|p|² − |q|²)/2. Hence d|y|²∧Im⟨y, dy⟩ = −2(|p|² − |q|²) dx∧dy and, with (2.4), dt∧a_e = (−t²)(−t)·d|y|²∧Im⟨y, dy⟩ = −2t³(|p|² − |q|²) dx∧dy. ∎

Check of (2.5) on the model. Φ = [â + κ̄b̂], e = â: y = κ̄b̂, p = κ, q = 0, t = 1/(1 + r²), a_e = −t·Im(κ dκ̄) = t·r² dθ, dt∧a_e = −2r³(1 + r²)^{−3} dr∧dθ = −2r²(1 + r²)^{−3} dx∧dy = −2t³|p|² dx∧dy.

## 3. The weighted flux identity

Throughout, a cut off pair is a pair of numbers 0 < τ₁ < τ₂ < 1 with a smooth nondecreasing θ: R → [0, 1], θ = 0 on (−∞, τ₁], θ = 1 on [τ₂, ∞), and ϑ := sup θ′ ≤ 2/(τ₂ − τ₁). (Mollify the piecewise linear function that rises from 0 to 1 on the middle half of [τ₁, τ₂]; mollification does not increase the supremum of the derivative.) χ = 1 − θ.

**Lemma A (weighted flux identity).** [PROVEN, uses (I-1), (K4)] Let Ω be a compact surface with smooth boundary in T² or in R² (Ω = T² is allowed), P a smooth field of rank one projectors on a neighbourhood of Ω, e a unit vector, t = t_e, (τ₁, τ₂, θ) a cut off pair, and suppose t > τ₂ on ∂Ω. Put

δ_Ω(P, e) = ∫_Ω F d²k − ∮_{∂Ω} a_e (∂Ω oriented as the boundary of Ω; δ_Ω = ∫_{T²}F if Ω = T²).

Then, with p, q of Lemma 0,

∫_Ω χ(t)·F d²k + 2∫_Ω θ′(t)·t³|p|² d²k = δ_Ω(P, e) + 2∫_Ω θ′(t)·t³|q|² d²k. (3.1)

The integrands with θ′(t) are supported in {τ₁ ≤ t ≤ τ₂}, where p, q are defined.

Proof. On the open set {t > 0}, ψ_e is a smooth unit frame and d a_e = F dx∧dy by (I-1). The 1-form θ(t)·a_e, extended by zero to {t < τ₁}, is smooth on a neighbourhood of Ω, because {t > 0} and {t < τ₁} are open and cover it, and θ(t) = 0 on the second. On {t > 0}, d(θ(t)a_e) = θ′(t) dt∧a_e + θ(t)F dx∧dy; on {t < τ₁} both sides vanish. By Stokes, and θ(t) = 1 on ∂Ω,

∮_{∂Ω} a_e = ∫_Ω θ′(t) dt∧a_e + ∫_Ω θ(t)F.

Subtract this from ∫_Ω F: ∫_Ω χ(t)F = δ_Ω + ∫_Ω θ′(t) dt∧a_e = δ_Ω − 2∫_Ω θ′(t)t³(|p|² − |q|²) by (2.5). ∎

Check of (3.1) with a nonzero defect. Φ = [â + κ̄b̂] on Ω = D̄_R, e = b̂, τ₂ < t_R := R²/(1 + R²). Here t = r²/(1 + r²), y = â/κ̄, q = 0, |p|² = r^{−6}, t³|p|² = (1 + r²)^{−3}, F = 2(1 + r²)^{−2}, and d²κ = π(1 + r²)² dt. So the left side is 2π∫₀^{t_R}χ dt + 2π∫₀^{t_R}θ′(t)(1 − t) dt = 2π∫₀^{t_R}χ dt + 2π(1 − t_R) + 2π∫₀^{t_R}θ dt = 2π. And δ = 2π by Lemma A′ (c) below.

**Lemma A′ (the defect).** [PROVEN, uses (I-1)]

(a) Let D be an open disc, P smooth near D̄, t_e > 0 on ∂D. Then δ_D(P, e) ∈ 2πZ, and on {t_e > 0}

a_e = −Im⟨e, P(dP)e⟩/t_e. (3.2)

(b) Let in addition Φ be a smooth field of rank one projectors near D̄ with t_e(Φ) > 0 on ∂D, and P_j smooth near D̄ with P_j → Φ uniformly on ∂D, sup_j ∮_{∂D}‖∂_τP_j‖² ds < ∞, and ∫_D F(P_j) → ∫_D F(Φ). Then δ_D(P_j, e) = δ_D(Φ, e) for all large j.

(c) For Φ = [â + κ̄b̂] and D = D_R: δ_D(Φ, â) = 0 and δ_D(Φ, b̂) = 2π.

(d) Let P: T² → CP^{N−1} be smooth with C = 1, D ⊂ T² an embedded open disc, Ω = T² ∖ D, t_e > 0 on ∂D. Then δ_Ω(P, e) = 2π − δ_D(P, e).

Proof. (a) Let ψ be a smooth unit frame on D̄ (I-1) and s = ⟨e, ψ⟩. On ∂D, s ≠ 0 and ψ_e = Pe/|s| = ψ·s̄/|s| = e^{−iϑ}ψ with e^{iϑ} = s/|s|. Then a_e = i⟨e^{−iϑ}ψ, d(e^{−iϑ}ψ)⟩ = a(ψ) + dϑ, and ∫_D F = ∮_{∂D}a(ψ) by (I-1). So δ_D = −∮_{∂D}dϑ = −2π·(winding number of s along ∂D). For (3.2): with u = Pe, ψ_e = u/|u| and, as in (2.4), ⟨ψ_e, dψ_e⟩ = i·Im⟨u, du⟩/|u|²; ⟨u, du⟩ = ⟨Pe, (dP)e⟩ = ⟨e, P(dP)e⟩ and |u|² = t_e.

(b) For large j, t_e(P_j) ≥ m := (1/2)min_{∂D}t_e(Φ) > 0 on ∂D. By (3.2) it suffices to show ∮_{∂D}⟨e, (P_j/t_j)(∂_τP_j)e⟩ ds → ∮_{∂D}⟨e, (Φ/t_Φ)(∂_τΦ)e⟩ ds (t_j = t_e(P_j), t_Φ = t_e(Φ)); then δ_D(P_j, e) → δ_D(Φ, e), and both lie in 2πZ by (a). The difference of the integrands is

⟨e, (P_j/t_j − Φ/t_Φ)(∂_τP_j)e⟩ + ⟨e, (Φ/t_Φ)∂_τ(P_j − Φ)e⟩.

The first term is bounded by sup_{∂D}‖P_j/t_j − Φ/t_Φ‖·‖∂_τP_j‖, and its integral by sup‖P_j/t_j − Φ/t_Φ‖·(|∂D|·∮‖∂_τP_j‖²)^{1/2} → 0. The second is integrated by parts on the closed curve ∂D (all functions are smooth): its integral is −∮⟨e, ∂_τ(Φ/t_Φ)(P_j − Φ)e⟩ ds → 0 by uniform convergence.

(c) t_â(Φ) = 1/(1 + |κ|²) > 0 on D̄_R, so ψ_â is a smooth frame on D̄_R and δ = 0 by Stokes. For e = b̂: with φ = â + κ̄b̂ and ψ_Φ = φ/|φ|, Φb̂ = φ⟨φ, b̂⟩/|φ|² = φ·κ/|φ|², so ψ_b̂ = (κ/|κ|)ψ_Φ = e^{iϑ}ψ_Φ with ϑ = arg κ, and a_b̂ = a(ψ_Φ) − dϑ. So ∮_{∂D_R}a_b̂ = ∫_{D_R}F(Φ) − 2π.

(d) ∫_Ω F = 2π − ∫_D F because C = 1, and ∂Ω is ∂D with the opposite orientation. ∎

## 4. The truncated chart

For a unit vector e and a cut off pair put

V_e = θ(t_e)·Pe/t_e, that is V_e = θ(t_e)·Y_e on {t_e > 0} and V_e = 0 on {t_e ≤ τ₁}.

V_e = 𝒱(P) with 𝒱(P) = φ(⟨e, Pe⟩)·Pe, φ(t) = θ(t)/t (φ = 0 for t ≤ τ₁), a smooth function of the matrix P. So V_e is a smooth C^N valued function wherever P is smooth, with |V_e| ≤ τ₁^{−1/2} and ⟨e, V_e⟩ = θ(t_e). Where θ(t_e) > 0, V_e ≠ 0 and P = [V_e].

**Lemma B (the chart is almost antiholomorphic).** [PROVEN, uses Lemmas 0, A] In the setting of Lemma A, suppose δ_Ω(P, e) = 0. Then

(4.1) ∫_Ω θ′(t)·t³|p|² d²k ≤ (ϑ + 1)·∫_Ω e_z d²k;

(4.2) ∫_Ω |∂_zV_e|² d²k ≤ K(τ₁, τ₂)·∫_Ω e_z d²k, K(τ₁, τ₂) = 2/τ₁² + 8ϑ² + 4ϑ.

Proof. (4.1) F ≥ −2e_z, so −∫_Ω χ(t)F ≤ 2∫_Ω e_z. By (3.1) with δ_Ω = 0 and (2.2), 2∫θ′t³|p|² = 2∫θ′t³|q|² − ∫χ(t)F ≤ 2ϑ∫_Ω e_z + 2∫_Ω e_z.

(4.2) On {t > 0}, ∂_zV_e = θ(t)∂_zY + θ′(t)(∂_zt)Y, and V_e vanishes on the open set {t < τ₁}. By (2.1), |θ(t)∂_zY|² ≤ e_z/τ₁² (θ(t) = 0 for t ≤ τ₁). By (2.3) and |Y|² = 1/t, |θ′(t)(∂_zt)Y|² = θ′(t)²·t³|p̄ + q|² ≤ 2ϑ·θ′(t)t³|p|² + 2ϑ²·t³|q|² ≤ 2ϑ·θ′(t)t³|p|² + 2ϑ²e_z. So

∫_Ω|∂_zV_e|² ≤ 2∫_Ω|θ∂_zY|² + 2∫_Ω|θ′(∂_zt)Y|² ≤ (2/τ₁²)∫e_z + 4ϑ(ϑ + 1)∫e_z + 4ϑ²∫e_z. ∎

Remark. (4.1) is the quantitative form of the maximum principle for the plurisubharmonic function |y|² of an antiholomorphic y: an ideal map cannot have a tentacle {t < τ₂} with zero defect, and a nearly ideal one pays for it in e_z. Lemma A also gives ∫_Ω χ(t)·tr g ≤ (4 + 2ϑ)∫_Ω e_z (use tr g = F + 4e_z and drop the |p|² term): the energy of all tentacles together is at most a constant times the excess. For N = 2 this is the degree zero statement of Lemma 6 of proof_rigidity.md in a smoothed form. For N ≥ 3 I do not know another proof.

**Lemma C (Cauchy transform on a disc).** [PROVEN, uses (K1)] Let f be smooth on a neighbourhood of D̄_R and S(κ) = (1/π)∫_{D_R} f(κ′)/conj(κ − κ′) d²κ′. Then S is smooth in D_R, ∂_κS = f in D_R, and ‖S‖_{L²(D_R)} ≤ 4R·‖f‖_{L²(D_R)}.

Proof. Fix κ₁ ∈ D_R and ζ₀ ∈ C_c^∞(D_R) with ζ₀ = 1 near κ₁. S = S₁ + S₂ with densities ζ₀f and (1_{D_R} − ζ₀)f. S₁ is smooth with ∂_κS₁ = ζ₀f by (K1). The density of S₂ vanishes near κ₁, so near κ₁ one may differentiate under the integral, and S₂ is smooth with ∂_κS₂ = 0 there (the kernel is antiholomorphic in κ). So ∂_κS = f near κ₁. For κ ∈ D_R only |κ − κ′| < 2R occurs, so S = (k·1_{D_{2R}}) ∗ (f·1_{D_R}) on D_R with k(κ) = 1/(πκ̄), and ‖k·1_{D_{2R}}‖₁ = (1/π)·2π·2R = 4R. Young's inequality. ∎

## 5. Interior: closeness to an antiholomorphic curve

Fixed data for the rest of the file.

Interior cut off pair: τ₁ = 1/200, τ₂ = 1/100, ϑ ≤ 400, K_a := K(τ₁, τ₂) ≤ 2·200² + 8·400² + 4·400 = 1361600; V^a := V_â with this pair.

Exterior cut off pair: σ₁ = 1/4, σ₂ = 1/2, ϑ ≤ 8, K_b := K(σ₁, σ₂) ≤ 32 + 512 + 32 = 576; V^b := V_b̂ with this pair.

**Proposition D (interior).** [PROVEN, uses Lemmas A′, B, C, (I-5), (K2)] Let P_j: T² → CP^{N−1} be smooth with C = 1, T_j → 0, λ_j = λ_π(P_j), E(P_j; D_{λ_j}(c_j)) = π, and suppose that P̃_j(κ) = P_j(c_j + λ_jκ) → Φ = [â + κ̄b̂] as in (I-5), and that for some R₂ ∈ (6, 7), P̃_j → Φ uniformly on ∂D_{R₂} with sup_j∮_{∂D_{R₂}}‖∂_τP̃_j‖² ds < ∞. Then for all large j there are antiholomorphic h_j: D_{R₂} → C^N with

(i) h_j → â + κ̄b̂ uniformly on D̄_{5.5};

(ii) ∫_{D_{5.5}} ‖P̃_j − [h_j]‖² d²κ ≤ C_B·T_j, C_B := 3136π·K_a ≤ 1.35·10¹⁰.

Proof. Let D = D_{R₂}, and j so large that R₂λ_j < π.

Step 1, the hypotheses of Lemma B. t_â(Φ) = 1/(1 + |κ|²) ≥ 1/50 on D̄. By uniform convergence on ∂D, t_â(P̃_j) > τ₂ = 1/100 on ∂D for large j. By (I-5), E(P̃_j; D) → E(Φ; D), and ∫_D e_z(P̃_j) ≤ πT_j/2 → 0, so ∫_D F(P̃_j) → ∫_D F(Φ) (F = tr g − 4e_z, and F(Φ) = tr g(Φ)). By Lemma A′ (b), (c), δ_D(P̃_j, â) = δ_D(Φ, â) = 0 for large j. Lemma B on Ω = D̄ gives

∫_D |∂_κV^a_j|² d²κ ≤ K_a·πT_j/2, V^a_j := 𝒱_a(P̃_j).

Step 2, the splitting. Let S_j be the Cauchy transform of ∂_κV^a_j on D (Lemma C) and h_j = V^a_j − S_j. Then h_j is smooth on D with ∂_κh_j = 0, and

‖S_j‖²_{L²(D)} ≤ 16R₂²·K_a·πT_j/2 ≤ 392π·K_a·T_j. (5.1)

Step 3, (i). 𝒱_a is Lipschitz on the compact set of rank one projectors, and 𝒱_a(Φ(κ)) = Φâ/t_â(Φ) = â + κ̄b̂ on D̄ because θ(t_â(Φ)) = 1 there (1/50 > τ₂). Since P̃_j → Φ in L²(D), V^a_j → â + κ̄b̂ in L²(D). With (5.1), d_j := h_j − (â + κ̄b̂) → 0 in L²(D). d_j is antiholomorphic on D, so for |κ| ≤ 5.5 the mean value property on D_{1/2}(κ) ⊂ D gives |d_j(κ)| ≤ (π/4)^{−1/2}‖d_j‖_{L²(D)} → 0.

Step 4, (ii). Let j be so large that |⟨â, h_j⟩ − 1| ≤ 1/2 on D̄_{5.5}; then |h_j| ≥ 1/2 there. Split D_{5.5} into B_j = {t_â(P̃_j) ≤ τ₁} and its complement.

On the complement θ(t_â) > 0, so P̃_j = [V^a_j] = [h_j + S_j], and by (1.1) ‖P̃_j − [h_j]‖ ≤ √2|S_j|/|h_j| ≤ 2√2|S_j|.

On B_j, V^a_j = 0, so S_j = −h_j and |S_j| ≥ 1/2; and ‖P̃_j − [h_j]‖² ≤ 2 ≤ 8|S_j|².

So ‖P̃_j − [h_j]‖² ≤ 8|S_j|² on D_{5.5}, and (ii) follows from (5.1): 8·392π·K_a = 3136π·K_a. ∎

Remarks. (1) In particular |B_j| ≤ 4‖S_j‖² ≲ T_j: the set where the map leaves the chart has area of order T at the bubble scale. (2) Proposition D uses the torus only through Step 1 (the defect is zero because no energy is lost). It does not distinguish a line from the conic [1 : κ̄ : Gκ̄²]: both are curves [h].

## 6. Exterior: the zeta pairing

The rescaled torus is T_j = R²/(2π/λ_j)(Z + iZ) with fundamental square Q_j = [−π/λ_j, π/λ_j)², and P̃_j is periodic. Fix a smooth nondecreasing η₀: R → [0, 1] with η₀ = 0 on (−∞, 4], η₀ = 1 on [5, ∞), η₀′ ≤ 2. For 5 < π/λ_j let η(κ) = η₀(|κ|) on Q_j, extended periodically; it is smooth, and |∂_κη| = η₀′(|κ|)/2 ≤ 1, supported in the closed annulus A = {4 ≤ |κ| ≤ 5}.

For |α| ≤ 3.2 let

G_α(κ) = conj( λ_j·[ζ(λ_j(κ − α)) − ζ(λ_jκ)] ),

ζ the Weierstrass zeta function of Γ (K3). G_α is periodic on the rescaled torus, antiholomorphic off its poles, and its poles in Q_j are α and 0, both in D₄. So η·G_α is a smooth periodic function. Let K_ζ = max_{|w| ≤ 5.5}|ζ_r′(w)| < ∞ (ζ_r is holomorphic in |w| < 2π and 5.5 < 2π).

**Lemma Z (the test function).** [PROVEN, uses (K3)] Let 3.2λ_j ≤ 1 and |α| ≤ 3.2. For κ in the closure of Q_j,

G_α(κ) = 1/conj(κ − α) − 1/κ̄ + E_α(κ), |E_α(κ)| ≤ K_ζ·|α|·λ_j², (6.1)

E_α is antiholomorphic on |κ| < 5.2/λ_j, and

sup_A |G_α| ≤ 1 + 3.2K_ζλ_j², ‖G_α‖_{L²(Q_j ∖ D₄)} ≤ 7.1 + 21K_ζλ_j. (6.2)

Proof. ζ = 1/z + ζ_r gives (6.1) with E_α(κ) = conj(λ_j[ζ_r(λ_j(κ − α)) − ζ_r(λ_jκ)]), which is antiholomorphic as long as |λ_jκ| < 5.2, because then |λ_j(κ − α)| < 6.2 < 2π. On the closed square |λ_jκ| ≤ π√2 < 4.45 and |λ_jα| ≤ 1, so the segment from λ_jκ to λ_j(κ − α) lies in |w| ≤ 5.45, and |ζ_r(λ_j(κ − α)) − ζ_r(λ_jκ)| ≤ λ_j|α|K_ζ. Next, 1/conj(κ − α) − 1/κ̄ = ᾱ/(κ̄·conj(κ − α)), and for |κ| ≥ 4, |κ − α| ≥ |κ| − 3.2 ≥ |κ|/5. On A this gives |G_α − E_α| ≤ 3.2/(4·0.8) = 1. And ∫_{|κ|>4}|α|²|κ|^{−2}|κ − α|^{−2} ≤ 3.2²·25·∫_{|κ|>4}|κ|^{−4} = 3.2²·25π/16, whose square root is at most 7.1; the L² norm of E_α over Q_j is at most K_ζ·3.2·λ_j²·(2π/λ_j) ≤ 21K_ζλ_j. ∎

**Proposition E (exterior).** [PROVEN, uses Lemmas A′, B, Z, (I-5)] In the setting of Proposition D suppose in addition that for some R₁ ∈ (3.5, 4), P̃_j → Φ uniformly on ∂D_{R₁} with sup_j∮_{∂D_{R₁}}‖∂_τP̃_j‖² ds < ∞. Let V^b_j = 𝒱_b(P̃_j), a smooth periodic function. Then for all large j:

(i) ∫_{Q_j ∖ D₄} |∂_κV^b_j|² d²κ ≤ K_b·πT_j/2;

(ii) for every |α| ≤ 3.2, |∫_A V^b_j·G_α·∂_κη d²κ| ≤ ‖G_α‖_{L²(Q_j∖D₄)}·(K_b·πT_j/2)^{1/2}.

Proof. (i) Work on T² with D = D_{R₁λ_j}(c_j) (embedded for large j) and Ω = T² ∖ D. On ∂D, t_b̂(P_j) → R₁²/(1 + R₁²) > 0.92 uniformly, so t_b̂ > σ₂ = 1/2 on ∂Ω for large j. As in Step 1 of Proposition D, ∫_{D_{R₁}}F(P̃_j) → ∫_{D_{R₁}}F(Φ), and by Lemma A′ (b), (c), δ_D(P_j, b̂) = 2π for large j (the forms are invariant under the rescaling). By Lemma A′ (d), δ_Ω(P_j, b̂) = 0. Lemma B on Ω: ∫_Ω|∂_zV_b̂|² d²k ≤ K_b∫_Ω e_z ≤ K_b·πT_j/2. In the variable κ, Ω is Q_j ∖ D_{R₁} ⊃ Q_j ∖ D₄.

(ii) V^b_j·η·G_α is smooth and periodic, so ∫_{Q_j}∂_κ(V^b_j·η·G_α) d²κ = 0. On the support of η, G_α is antiholomorphic, so ∂_κ(ηG_α) = G_α∂_κη, supported in A. Hence

∫_A V^b_j·G_α·∂_κη d²κ = −∫_{Q_j∖D₄} η·G_α·∂_κV^b_j d²κ,

and Cauchy Schwarz with (i) and 0 ≤ η ≤ 1 gives (ii). ∎

This is where the torus enters: V^b_j is one smooth function on all of the exterior, and the test function is periodic. For the constant test function this is Lemma 8 of proof_rigidity.md, where the L² norm of the test function is the area of the torus and the outcome is T ≳ λ². Here the test function decays like |κ|^{−2} and its L² norm is bounded on the bubble scale.

## 7. Theorem Q

**Theorem Q.** [PROVEN; δ_Q by compactness; uses (I-1), (I-3), (I-5), (I-R), (K1) to (K4)] Let N ≥ 2 and C₀ := 2.4·10¹⁸. There is δ_Q = δ_Q(N) > 0 such that for every smooth P: T² → CP^{N−1} with C = 1 (orientation (N3)) and T ≤ δ_Q, with λ = λ_π(P) and c* any point with E(P; D_λ(c*)) = π, the disc D_{3.2λ}(c*) is embedded and there is a line map L(k) = [a + conj(k_x + ik_y − z₀)·b], a, b independent, with

(Q1) ∫_{D_{3.2λ}(c*)} ‖P − L‖² d²k ≤ C₀·λ²·T,

(Q2) in the normal form L = [sλâ_L + conj(z − z_L)b̂_L] with (â_L, b̂_L) an orthonormal basis of Π_L and s > 0: |z_L − c*| ≤ λ/8 and 7/8 ≤ s ≤ 8/7.

This is (Q) of proof_extremal_reduction.md with C_Q = C₀.

Proof. Suppose not. Then for every j ≥ 1 there are P_j with T_j ≤ 1/j and a centre c_j with E(P_j; D_{λ_j}(c_j)) = π, λ_j = λ_π(P_j), for which the conclusion fails. T_j > 0 by (I-0), and T_j → 0. I show that along a subsequence the conclusion holds for all large j, a contradiction.

Step 0, subsequence. By (I-5), λ_j → 0 and along a subsequence P̃_j → Φ = [â + κ̄b̂]. By (I-3) on U = D₈, applied twice, there are R₂ ∈ (6, 7) and R₁ ∈ (3.5, 4) and a further subsequence with P̃_j → Φ uniformly on both circles and bounded ∮‖∂_τP̃_j‖² ds on both. Take j so large that 5 < π/λ_j, 3.2λ_j ≤ 1, and that Propositions D and E apply. Let h_j be as in Proposition D. All statements below are for large j. Fix an orthonormal basis of C^N beginning with â, b̂ and write

h_j = h^a·â + h^b·b̂ + h^⊥, h^a = ⟨â, h_j⟩, h^b = ⟨b̂, h_j⟩, h^⊥ ⊥ â, b̂

(the index j is dropped on components). By Proposition D (i), h^a → 1, h^b → κ̄, h^⊥ → 0 uniformly on D̄_{5.5}.

Step 1, the pole. conj(h^b) is holomorphic on D_{R₂} and tends to κ uniformly on D̄_{5.5}. Given ε ∈ (0, 1), for large j, |conj(h^b) − κ| < ε on D̄_{5.5}, and by Rouché's theorem on |κ| = 5.5 and on |κ| = ε, conj(h^b) has exactly one zero κ₀ = κ₀,j in D_{5.5}, it is simple, and |κ₀| < ε. So κ₀ → 0, and h^b = conj(κ − κ₀)·g with g antiholomorphic and without zeros in D_{5.5}, continuous on D̄_{5.5}. On |κ| = 5.5, g = h^b/conj(κ − κ₀) → 1 uniformly, so by the maximum principle g → 1 uniformly on D̄_{5.5}.

Step 2, the chart at infinity of the curve. On D_{5.5} ∖ {κ₀} put H = h_j/h^b. Then H − b̂ = n/h^b with n := h^a·â + h^⊥ → â uniformly on D̄_{5.5}, and

H = b̂ + ρ/conj(κ − κ₀) + H_r, ρ := n(κ₀)/g(κ₀), H_r := (n/g − ρ)/conj(κ − κ₀).

H_r is antiholomorphic on D_{5.5} (removable singularity), with values orthogonal to b̂, and ρ → â. On |κ| = 5.5, |H_r| ≤ |n/g − ρ|/(5.5 − |κ₀|) → 0 uniformly, so by the maximum principle

H_r → 0 uniformly on D̄_{5.5}, ρ → â. (7.1)

Multiplying back,

h_j = g·[ρ + conj(κ − κ₀)(b̂ + H_r)] on D_{5.5}. (7.2)

Step 3, V^b is close to H on the annulus. On A, t_b̂([h_j]) = |h^b|²/|h_j|² → |κ|²/(1 + |κ|²) ≥ 16/17 uniformly, so for large j, θ_b(t_b̂([h_j])) = 1 and 𝒱_b([h_j]) = [h_j]b̂/t_b̂ = h_j/⟨b̂, h_j⟩ = H on A. 𝒱_b(P) = φ(⟨b̂, Pb̂⟩)·Pb̂ with φ = θ_b(t)/t satisfies, for rank one projectors P, P′ with t = ⟨b̂, Pb̂⟩, t′ = ⟨b̂, P′b̂⟩,

|𝒱_b(P) − 𝒱_b(P′)| ≤ |φ(t) − φ(t′)|·|Pb̂| + φ(t′)·|(P − P′)b̂| ≤ (sup|φ′| + sup φ)·‖P − P′‖ ≤ 52·‖P − P′‖,

because |t − t′| ≤ ‖P − P′‖, φ ≤ 1/σ₁ = 4 and |φ′| ≤ ϑ/σ₁ + 1/σ₁² ≤ 32 + 16. Hence, by Cauchy Schwarz, |A| = 9π and Proposition D (ii),

∫_A |V^b_j − H| d²κ ≤ 52·(9π)^{1/2}·(C_B·T_j)^{1/2}. (7.3)

Step 4, the contour integral. Fix |α| ≤ 3.2. H·G_α·η is smooth on a neighbourhood of A and H·G_α is antiholomorphic there, so by (K4) (η = 0 on the inner circle, η = 1 on the outer one)

∫_A H·G_α·∂_κη d²κ = ∫_A ∂_κ(H·G_α·η) d²κ = (i/2)∮_{|κ|=5} H·G_α dκ̄,

the circle run counterclockwise. For f holomorphic near the circle, ∮conj(f) dκ̄ = conj(∮f dκ). By (6.1), conj(G_α) = 1/(κ − α) − 1/κ + conj(E_α) with conj(E_α) holomorphic on D_{5.2/λ_j} ⊃ D̄₅, and conj(H) = conj(b̂) + ρ̄/(κ − κ₀) + conj(H_r) componentwise, with conj(H_r) holomorphic on D_{5.5}. The products contribute to ∮_{|κ|=5} … dκ as follows.

1. Constant times 1/(κ − α) − 1/κ: 2πi(1 − 1) = 0. Constant times conj(E_α): 0.
2. ρ̄/(κ − κ₀) times 1/(κ − α) − 1/κ = α/(κ(κ − α)): a rational function with all poles in D₅ which is O(|κ|^{−3}) at infinity; by Cauchy's theorem its integral over |κ| = 5 equals that over |κ| = r for every r > 5, which tends to 0. So 0.
3. ρ̄/(κ − κ₀) times conj(E_α): 2πi·ρ̄·conj(E_α(κ₀)).
4. conj(H_r) times 1/(κ − α) − 1/κ: 2πi·conj(H_r(α) − H_r(0)). conj(H_r) times conj(E_α): 0.

Taking conjugates, ∮_{|κ|=5}H·G_α dκ̄ = −2πi·[H_r(α) − H_r(0) + ρ·E_α(κ₀)], and therefore

∫_A H·G_α·∂_κη d²κ = π·[H_r(α) − H_r(0)] + π·ρ·E_α(κ₀). (7.4)

Step 5, the regular part is constant up to T^{1/2}. By (7.4), |∂_κη| ≤ 1, (7.3), Proposition E (ii) and Lemma Z,

π|H_r(α) − H_r(0)| ≤ sup_A|G_α|·∫_A|H − V^b_j| + |∫_A V^b_j·G_α·∂_κη| + π|ρ|·|E_α(κ₀)|

≤ (1 + 3.2K_ζλ_j²)·52(9π)^{1/2}(C_BT_j)^{1/2} + (7.1 + 21K_ζλ_j)(K_bπT_j/2)^{1/2} + π|ρ|·3.2K_ζλ_j².

By Theorem R (I-R), λ_j² ≤ λ_j·(T_j/c_N)^{1/2}, and λ_j → 0, |ρ| → 1. So for large j the last term is at most T_j^{1/2}, 1 + 3.2K_ζλ_j² ≤ 2 and 7.1 + 21K_ζλ_j ≤ 8, and

|H_r(α) − H_r(0)| ≤ C_H·T_j^{1/2} for all |α| ≤ 3.2, C_H := (104(9π)^{1/2}C_B^{1/2} + 8(πK_b/2)^{1/2} + 1)/π ≤ 2.04·10⁷. (7.5)

Step 6, the line. Put b′ = b̂ + H_r(0), ℓ(κ) = ρ + conj(κ − κ₀)·b′, and L̃_j(κ) = [ℓ(κ)]. By (7.1), ρ → â and b′ → b̂, so ρ, b′ are independent for large j, L̃_j is a line map, and ℓ → â + κ̄b̂ uniformly on D̄₅; in particular |ℓ| ≥ 1/2 on D_{3.2}. By (7.2), [h_j] = [ℓ + ε_j] on D_{3.2} with ε_j = conj(κ − κ₀)(H_r(κ) − H_r(0)), |ε_j| ≤ 3.3·C_H·T_j^{1/2} by (7.5) (g has no zeros; |κ − κ₀| ≤ 3.3). By (1.1),

‖[h_j] − L̃_j‖ ≤ √2|ε_j|/|ℓ| ≤ 2√2·3.3·C_H·T_j^{1/2} on D_{3.2}.

With Proposition D (ii) and |D_{3.2}| = π·3.2²,

∫_{D_{3.2}}‖P̃_j − L̃_j‖² ≤ 2∫_{D_{3.2}}‖P̃_j − [h_j]‖² + 2∫_{D_{3.2}}‖[h_j] − L̃_j‖² ≤ (2C_B + 2π·3.2²·8·3.3²·C_H²)·T_j ≤ 2.4·10¹⁸·T_j.

Let L_j(k) = L̃_j((k − c_j)/λ_j) = [λ_jρ + conj(k − c_j − λ_jκ₀)·b′], a line map in the sense of Section 1 of the reduction file (k is identified with k_x + ik_y). Since 3.2λ_j < π the disc is embedded, and d²k = λ_j²d²κ gives (Q1) with C₀.

Step 7, (Q2). Let μ = ⟨b′, ρ⟩/|b′|² and ρ_⊥ = ρ − μb′ ⊥ b′. Then ℓ = ρ_⊥ + (conj(κ − κ₀) + μ)b′ = ρ_⊥ + conj(κ − κ_L)b′ with κ_L = κ₀ − μ̄. With â_L = ρ_⊥/|ρ_⊥|, b̂_L = b′/|b′|, s = |ρ_⊥|/|b′|: L̃_j = [s·â_L + conj(κ − κ_L)·b̂_L] and L_j = [sλ_j·â_L + conj(z − z_L)·b̂_L], z_L = c_j + λ_jκ_L. As j → ∞, ρ → â, b′ → b̂ and κ₀ → 0, so μ → ⟨b̂, â⟩ = 0, κ_L → 0 and s → 1. For large j, |z_L − c_j| = λ_j|κ_L| ≤ λ_j/8 and 7/8 ≤ s ≤ 8/7.

So for large j along the subsequence the conclusion holds for (P_j, c_j). Contradiction. ∎

**Corollary Q1 (the linear law).** [PROVEN given Theorem F′ of proof_extremal_reduction.md, INHERITED, not rechecked here] For every N ≥ 2 and d ≥ 1 there is c(N, d) > 0 such that every lowest or highest isolated band with |C| = 1 of an N band same-position model of range d satisfies T ≥ c(N, d)·r, r = D/W. With the constant of Theorem F′: c = min(δ_Q, 1/(2·10⁴·C₀), 1/(43648·C₀ + 36d²/c_N)).

Remarks.

1. C₀ does not depend on N. The dependence on N is in δ_Q only, through the compactness argument (Proposition 5) and through c_N in Step 5. The number 2.4·10¹⁸ has no significance; it comes from the thresholds τ₂ = 1/100 forced by the radius 7 of the interior disc and from squaring twice.
2. What is actually proved is slightly more than (Q): P̃ is within C·T^{1/2} in L²(D_{5.5}) of an antiholomorphic curve [h] (Proposition D), and [h] is within C·T^{1/2} of a line map uniformly on D_{3.2} (Step 6). The radius 3.2 can be replaced by any fixed radius, with other constants, by moving the annulus A and the circles outwards.
3. The exponent cannot be improved: by patch 4 of the review record of the reduction file, the conic core [1 : κ̄ : εκ̄²] cut off on a fixed rescaled annulus has distance of order ε from lines and T of order ε² + λ². I did not recheck that computation. In the proof this is the case where the growing coefficient of H_r saturates (7.5).
4. Where the three obstructions of Section 4 of the reduction file are met. The conic is excluded in Step 5 by the periodic test function (global). Thin tentacles inside and outside the disc are controlled by Lemma A: their total energy and the derivative of the cut off chart are bounded by the excess. Weak convergence is enough because only two good circles and L² convergence on a disc are used.
5. N = 2 is included (h^⊥ is absent). Prior work, checked first hand by the session lead on 2026-11-28 (arXiv 2603.25361 v1, HTML): Rupflin and Woodward, Theorem 1.1(ii), for every degree one v ∈ H¹(Σ, S²), Σ closed of positive genus, δ_v the energy defect: ‖v_a − Rπ_λ‖_{H¹(D_ι, g_{π,λ})} ≤ C δ_v^{1/2} (1.8) and λ⁻¹ ≤ C δ_v^{1/2} (1.9), g_{π,λ} = π_λ*g_{S²}, C depending on the surface, not explicit; exponents stated sharp. The weight of g_{π,λ} is of order λ² on a disc of radius of order 1/λ, so the L² part of (1.8) gives (Q1) for N = 2 up to comparing their λ with 1/λ_π (not carried out here), and (1.9) is Theorem R for N = 2. So N = 2 of (Q) is known, in a stronger norm; what this file adds there is another proof and the explicit C₀. Their paper has only the target S². Nothing here depends on it.
6. Statement for C = −1: apply the theorem to the reflected map (N3); line maps become [a + (k_x + ik_y − z₀)·b].

## 8. Numerical checks

None of this is part of a proof. Script `q_check.py`, CPU, two threads, 6 s. Lowest band of the three band family A of proof_extremal.md (ε = 0.35, v = 1, g = 0.4, Δ = 1; Chern number 1, T = 0.243), grid L = 400, derivatives by the sum over states with analytic ∂H, periodic trapezoid rule.

A. Lemma A on Ω = T² [NUMERICAL], where it reads ∫χ(t)F + 2∫θ′(t)t³(|p|² − |q|²) = 2π. Six random unit vectors e ∈ C³ and three cut off pairs each: the left side divided by 2π is 1.000000 in 14 of 18 cases, and 0.99969, 0.99991, 0.99998, 1.000005 in four of the six cases with τ₂ = 0.1, where the layer is thin on the grid. With p and q exchanged the same expression gives values between −0.85 and +1.0. So the sign and the factor in (2.5) and (3.1) are confirmed on a map that is far from ideal.

B. Lemma A on the complement Ω of a disc D around the deepest zero of t_e, and Lemma B [NUMERICAL]. Random e, thresholds τ₂ = 0.9·min over the circle of t, τ₁ = τ₂/2, only cases where the layer {t < τ₂} meets Ω in a set of area at least 0.01 (eight cases, areas 0.56 to 5.4). In all eight: defect on Ω equal to 0 within 3·10⁻⁵ (in units of 2π), defect on D equal to 2π within 4·10⁻⁴ relative; (4.1) in the sharper form ∫θ′t³|p|² ≤ ∫θ′t³|q|² + ∫χe_z holds, with the two sides within 0.1 to 3 percent of each other (for example 1.9638 against 2.0193); ∫_Ω|∂_zV_e|² is between 5·10⁻⁴ and 7·10⁻³ of the bound K·∫_Ω e_z of (4.2).

C. Periodicity of ζ(z − a) − ζ(z) for the lattice 2πZ + 2πiZ [NUMERICAL], with ζ summed over symmetric squares of 801² lattice points: the function changes by at most 1.1·10⁻⁷ under z ↦ z + 2π and z ↦ z + 2πi.

The scaling of (Q1) was looked at later (`q1_check.py`, `out_q1_check.txt`, 2026-11-28; centre taken at k = 0, best fitted line map on D_{3.2λ}): ∫‖P − L‖²/λ⁴ is 0.164, 0.091, 0.076, 0.071 for the three orbital middle band at ρ = 0.4, 0.2, 0.1, 0.05 (tends to a constant, so the rate T^{1/2} is attained there) and 0.22, 0.090, 0.019, 0.0043 for the two orbital family at ρ = 0.7, 0.5, 0.25, 0.12. Consistent with (Q1); not a test of the constant. Not tested numerically: Propositions D and E, the contour formula (7.4).

## 9. Dependency list

1. Lemma 0: elementary.
2. Lemma A: Lemma 0, (I-1) (da = F), Stokes.
3. Lemma A′: (I-1) (frame on a disc), Stokes; (d) uses C = 1.
4. Lemma B: Lemmas 0, A.
5. Lemma C: (K1), Young.
6. Proposition D: Lemmas A′, B, C; (I-5); mean value property.
7. Lemma Z: (K3).
8. Proposition E: Lemmas A′, B, Z; (I-5).
9. Theorem Q: Propositions D, E; (I-0), (I-3), (I-5), (I-R); (K2), (K4).
10. Corollary Q1: Theorem Q and Theorem F′ of proof_extremal_reduction.md.
11. Through (I-5) and (I-R), everything depends on Hélein's regularity theorem as cited in proof_rigidity.md. Nothing depends on a numerical result, on Lemma P of proof_nband.md, on Lemmas 6 to 8 or Theorem S of proof_rigidity.md, or on proof_extremal.md.

## 10. What remains open

1. An explicit δ_Q(N), hence an explicit constant in the linear law. The proof is by contradiction at fixed N.
2. Whether δ_Q can be taken independent of N (C₀ is).
3. The H¹ version of (Q), and the sharp constant.
4. |C| ≥ 2.
5. Review. This file has had no reader. Theorem F′ and the inherited statements were not rechecked here.

## 11. Where an error would most likely be

In decreasing order of my own doubt.

1. Lemma B and its use. The whole proof rests on bounding the term θ′(t)(∂_zt)Y of ∂_zV, which contains the antiholomorphic derivative p of the chart in the transition layer, by the excess. This comes from the identity (3.1) and needs three things at once: the sign pattern in (2.5) (the |p|² term on the left, the |q|² term on the right), the bound t³|q|² ≤ e_z of (2.2), and the defect being exactly zero. Checks A and B support the first and third on one map; (2.2) is two lines. If the identity had the opposite sign pattern the method would give nothing. The short length of this proof compared with the standing of the problem is itself a reason to have Lemma A and Lemma B refereed first.
2. The defect on the exterior, Lemma A′ (b), (d) and Proposition E (i). δ_Ω = 2π − δ_D uses C = 1, and δ_D(P_j, b̂) = 2π is obtained by passing to the limit in a boundary integral under uniform convergence plus a bound on the tangential energy only (integration by parts on the circle). An error of 2π here would destroy (i). Also to check: that Lemma B is applied on the complement of D_{R₁} and used only on the smaller set Q_j ∖ D₄.
3. Theorem Q, Steps 4 and 5: the contour integral (orientation, the conjugation rule ∮conj(f)dκ̄ = conj(∮f dκ), the vanishing of the pole times rational term), the factor in (K4), and the treatment of the correction E_α, which is of order λ² and is absorbed by Theorem R. If Theorem R were not available the result would read ∫‖P − L‖² ≤ C·λ²(T + λ⁴).
4. Proposition D, Step 4: on the bad set the estimate uses |S| = |h| ≥ 1/2, which needs ⟨â, h⟩ close to 1 on all of D_{5.5}; on the good set it uses P = [V] wherever θ > 0. And Step 3: L² convergence of V^a_j needs θ(t_â(Φ)) = 1 on the closed disc of radius R₂ < 7, which is why τ₂ = 1/100.
5. Step 3 of Theorem Q: the identification 𝒱_b([h_j]) = H on the annulus and the Lipschitz constant. The comparison of V^b with H is in L¹(A) only, which is enough because G_α∂_κη is bounded.
6. The logic of the contradiction: the negation of (Q) with C_Q = C₀ fixed, the order of the subsequences (Proposition 5, then two good circles), and "for large j" used finitely many times. (Q2) is read off from the limits ρ → â, b′ → b̂, κ₀ → 0.
7. Cited facts recalled from memory: the properties of ζ in (K3) (in particular that ζ(z + ω) − ζ(z) is constant, supported by check C) and the Cauchy Pompeiu formula with the conjugated kernel.
8. Inherited statements: Proposition 5 (with Hélein's theorem), Lemma 3, Theorem R, and Theorem F′ for the corollary.
9. Arithmetic of the constants K_a, K_b, C_B, C_H, C₀. An error there changes the number C₀ and nothing else.

## Review record and patches (2026-11-28)

1. The session lead (Fable) read the file line by line: Lemma 0, A, A′, B, C, Propositions D and E, the seven steps of Theorem Q and the five terms of the contour integral. No error found.
2. Codex, read only, hostile brief (`out_codex_referee_Q.txt`). Verdict: no fatal finding; one fixable gap; with the fix, (Q1) and (Q2) follow for one and the same line map and the constant 2.4·10¹⁸ stands (it recomputed C_B ≤ 1.3415·10¹⁰, C_H ≤ 2.0388·10⁷, final coefficient ≤ 2.330·10¹⁸). It rederived Lemma A from scratch (Re β ∧ Im β with β = ⟨y, dy⟩), the defects on both regions, the Cauchy transform bound, and the contour integral including coinciding poles.

The statements below replace the corresponding ones above.

P1 (the fixable gap). Proposition D, Step 4: the cut off θ may vanish on an interval to the right of τ₁, so "θ(t) > 0 off B_j" is not justified with B_j = {t ≤ τ₁}. Define instead B_j = {κ ∈ D_{5.5} : θ(t_â(P̃_j)) = 0}. On B_j, V^a_j = 0, S_j = −h_j, |S_j| ≥ 1/2 and ‖P̃_j − [h_j]‖² ≤ 2 ≤ 8|S_j|². Off B_j, V^a_j ≠ 0 and P̃_j = [V^a_j]. Same C_B.

P2. Lemma A′: integrality of the defect is proved there for discs, the torus and disc complements, which are the only regions used. For a general connected compact Ω with nonempty boundary the pulled back line bundle is trivial (H²(Ω; Z) = 0) and the defect is −2π times the sum of the winding numbers of ⟨e, ψ⟩ on the oriented boundary components, for a global frame ψ.

P3. Remark after Lemma B and Remark 4 of Section 7: what is shown is ∫χ(t)·tr g ≤ (4 + 2ϑ)∫e_z, that is the energy where χ = 1 and the weighted energy of the transition layer, not the unweighted energy of all of {t < τ₂}.

P4. Section 6: for α = 0, G_0 ≡ 0; the statement about two poles is for α ≠ 0. Section 9, item 11: through Theorem R the result depends indirectly on Lemma 8 of proof_rigidity.md and, for N ≥ 3, on Lemma P of proof_nband.md. The independence claim holds for direct dependencies only.

3. Gemini 4 Neon through agy, reading only, hostile brief (`out_agy_referee_Q.txt`). Verdict: no fatal finding; the same fixable gap as P1, found independently, with the same fix; six minor points. It rederived (2.1) to (2.5) and (3.1) from scratch and tested them on [â + κ̄b̂], [â + κb̂] and radial degree zero tentacles. Further patches:

P5. Section 0, item 3: read "t³|⟨y, ∂_zy⟩|² ≤ e_z, so the last integrand is at most 2|χ′(t)|·e_z ≤ 2ϑe_z".

P6. Lemma A′ (d): D must have an embedded closed disc as closure (radius < π), so that Ω = T² ∖ D has smooth boundary. In Proposition E, R₁λ_j < 4λ_j < π for large j.

P7. (I-1): the identity d a(ψ) = F dx∧dy is pointwise and its proof in proof_rigidity.md Lemma 1 (b) is local, so it holds for every smooth unit frame on every open set; Lemma A uses it on {t > 0}, which need not be simply connected.

P8. Bookkeeping: 𝒱_a, 𝒱_b are the maps 𝒱 of Section 4 for (â, interior pair) and (b̂, exterior pair), θ_b the exterior cut off. Proposition E uses (K3), not Lemma Z; Lemma Z is used in Step 5 of Theorem Q. In Step 0, Lemma 3 applies on D₈ because E(P̃_j; D₈) ≤ 2π(1 + T_j) once 8λ_j < π.

P9. Section 11, item 3: ζ_r(w) = O(w³), so in fact |E_α(κ₀)| = O(λ_j⁴); not used.

## 12. Files

1. `proof_Q.md`: this file.
2. `q_check.py`: the checks of Section 8. Run as `python q_check.py`.

No existing file was modified.
