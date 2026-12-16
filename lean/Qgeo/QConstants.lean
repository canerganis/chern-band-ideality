import Mathlib

/-!
# Theorem Q (`thm:Q`): every numeric step of the proof

Source: `qgeo/paper/main.tex`, statement of Theorem `thm:Q` (line 453) and the remark after it
(line 456), Appendix `app:Q` (lines 875 to 965): the cut off pair (l.890), Lemma `lem:QB`
(l.911 to 918), Lemma `lem:QC` (l.921), the fixed data (l.924), Proposition `prop:QD`
(l.926 to 931), the cut off `η` and `G_α` (l.933), Lemma `lem:QZ` (l.935 to 940),
Proposition `prop:QE` (l.942 to 947), the proof of Theorem Q, Steps 1 to 7 (l.949 to 963) and
the referee line (l.965).

What this file does: every place where that proof turns numbers into numbers is one statement on
real (or complex) numbers, in the order of the paper. Hypotheses are the bounds the paper has at
that point (pointwise bounds, integrated bounds, the "for large `j`" smallness conditions); the
analysis that produces them (flux identity, Stokes, Cauchy transform, Young, Cauchy Schwarz,
Minkowski, polar coordinates, compactness, Rouché, residues) stays on paper. Lemma `lem:Q0` is in
`Qgeo.ChartFormulas` and is not repeated here.

Results.
* The final coefficient `2 C_B + 2π·3.2²·8·3.3²·C_H²` with the exact chain
  `C_B = 3136 π K_a`, `K_a ≤ 1361600`, `K_b ≤ 576` is at most `2.330×10¹⁸`, hence at most
  `2.4×10¹⁸` (`final_exact`). The referee values `C_B ≤ 1.3415×10¹⁰`, `C_H ≤ 2.0388×10⁷` are
  reproduced from the exact chain (`CB_bounds`, `CH_exact_le`), and the referee pair gives
  `≤ 2.330×10¹⁸` (`final_referee`). But `C_H ≤ 2.0388×10⁷` does not follow from the rounded
  `C_B ≤ 1.3415×10¹⁰` either (`CH_from_referee_CB_gt`).
* Rounding finding (`CH_from_rounded_CB_gt`, `final_from_paper_rounded_gt`): the paper's printed
  rounded bound `C_B ≤ 1.35×10¹⁰` does *not* give `C_H ≤ 2.04×10⁷` (it gives `C_H > 2.04×10⁷`);
  `C_H ≤ 2.04×10⁷` holds only with the exact `C_B = 3136πK_a`. And the printed rounded pair
  `(1.35×10¹⁰, 2.04×10⁷)` gives a final coefficient above `2.330×10¹⁸` (below `2.4×10¹⁸`). The
  conclusion of Theorem Q is unaffected.
* The Lipschitz constant `52` of Step 3 is not derived in the paper; `lip52_reconstruction` is
  our reconstruction `1/σ₁ + ϑ/σ₁ + 1/σ₁² = 4 + 32 + 16 = 52` of the derivative bound along the
  matrix segment, stated as such.
-/

namespace Qgeo.QConstants

open Real

/-! ## Helpers -/

/-- Product of three bounded nonnegative factors. -/
theorem mul3_le {a b c A B C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) : a * b * c ≤ A * B * C := by
  have hA : 0 ≤ A := ha0.trans ha
  have hB : 0 ≤ B := hb0.trans hb
  exact mul_le_mul (mul_le_mul ha hb hb0 hA) hc hc0 (mul_nonneg hA hB)

/-! ## Part 1. Cut off pairs and the constant `K` (l.890, l.912, l.924) -/

/-- The constant of Lemma `lem:QB`, main.tex l.912: `K = 2/τ₁² + 8ϑ² + 4ϑ`. -/
noncomputable def Kfun (τ₁ ϑ : ℝ) : ℝ := 2 / τ₁ ^ 2 + 8 * ϑ ^ 2 + 4 * ϑ

/-- main.tex l.890 and l.924, "Interior pair `τ₁ = 1/200`, `τ₂ = 1/100`, `ϑ ≤ 400`": the cut off
pair has `ϑ := sup θ' ≤ 2/(τ₂ − τ₁)`, and `2/(1/100 − 1/200) = 400`. -/
theorem vartheta_a : (2 : ℝ) / (1 / 100 - 1 / 200) = 400 := by norm_num

/-- main.tex l.890 and l.924, "Exterior pair `σ₁ = 1/4`, `σ₂ = 1/2`, `ϑ ≤ 8`":
`2/(1/2 − 1/4) = 8`. -/
theorem vartheta_b : (2 : ℝ) / (1 / 2 - 1 / 4) = 8 := by norm_num

/-- `K` is nondecreasing in `ϑ ≥ 0`. -/
theorem Kfun_mono {τ₁ ϑ ϑ' : ℝ} (h0 : 0 ≤ ϑ) (h : ϑ ≤ ϑ') : Kfun τ₁ ϑ ≤ Kfun τ₁ ϑ' := by
  unfold Kfun
  nlinarith

/-- main.tex l.924, "`K_a ≤ 1361600`": with `τ₁ = 1/200` and `0 ≤ ϑ ≤ 2/(τ₂ − τ₁)`,
`K = 2/τ₁² + 8ϑ² + 4ϑ ≤ 80000 + 1280000 + 1600 = 1361600`; equality at `ϑ = 400`. The hypothesis
`ϑ ≤ 2/(τ₂ − τ₁)` is the definition of a cut off pair (l.890); that such a `θ` exists is on
paper. -/
theorem K_a_le {ϑ : ℝ} (h0 : 0 ≤ ϑ) (h : ϑ ≤ 2 / (1 / 100 - 1 / 200)) :
    Kfun (1 / 200) ϑ ≤ 1361600 := by
  rw [vartheta_a] at h
  have := Kfun_mono (τ₁ := 1 / 200) h0 h
  have e : Kfun (1 / 200) 400 = 1361600 := by unfold Kfun; norm_num
  linarith

example : Kfun (1 / 200) 400 ≤ 1361600 := K_a_le (by norm_num) (by norm_num)

/-- main.tex l.924, "`K_b ≤ 576`": with `σ₁ = 1/4`, `0 ≤ ϑ ≤ 2/(σ₂ − σ₁) = 8`,
`K = 32 + 512 + 32 = 576`; equality at `ϑ = 8`. -/
theorem K_b_le {ϑ : ℝ} (h0 : 0 ≤ ϑ) (h : ϑ ≤ 2 / (1 / 2 - 1 / 4)) :
    Kfun (1 / 4) ϑ ≤ 576 := by
  rw [vartheta_b] at h
  have := Kfun_mono (τ₁ := 1 / 4) h0 h
  have e : Kfun (1 / 4) 8 = 576 := by unfold Kfun; norm_num
  linarith

example : Kfun (1 / 4) 8 ≤ 576 := K_b_le (by norm_num) (by norm_num)

/-- The sharp values (equality in `K_a_le`, `K_b_le`). -/
theorem K_values : Kfun (1 / 200) 400 = 1361600 ∧ Kfun (1 / 4) 8 = 576 := by
  unfold Kfun; norm_num

/-! ## Part 2. `V_e` and Lemma `lem:QB` (l.909 to 918) -/

/-- main.tex l.909, "`|V_e| ≤ τ₁^{-1/2}`": `V_e = θ(t)Pe/t` with `|Pe| = t^{1/2}`; where
`θ(t) > 0` one has `t ≥ τ₁`, and `θ ≤ 1`. (`|Pe| = √t` is on paper.) -/
theorem V_bound {θ t τ₁ : ℝ} (hτ : 0 < τ₁) (ht : τ₁ ≤ t) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * √t / t ≤ 1 / √τ₁ := by
  have htp : 0 < t := hτ.trans_le ht
  have hst : 0 < √t := sqrt_pos.2 htp
  have hsτ : 0 < √τ₁ := sqrt_pos.2 hτ
  have hss : √τ₁ ≤ √t := sqrt_le_sqrt ht
  have hm : √t * √t = t := mul_self_sqrt htp.le
  calc θ * √t / t = θ / √t := by
        rw [div_eq_div_iff htp.ne' hst.ne', mul_assoc, hm]
    _ ≤ 1 / √t := by gcongr
    _ ≤ 1 / √τ₁ := one_div_le_one_div_of_le hsτ hss

example : (1 : ℝ) * √1 / 1 ≤ 1 / √1 := V_bound (by norm_num) le_rfl (by norm_num) le_rfl

/-- Lemma `lem:QB`, main.tex l.915, first bound, pointwise ingredients: "`F ≥ −2e_z`" with
`0 ≤ χ ≤ 1` gives `χF ≥ −2e_z`; "Lemma Q0(2)" `t³|q|² ≤ e_z` with `0 ≤ θ' ≤ ϑ` gives
`θ't³|q|² ≤ ϑ e_z`. -/
theorem QB_pointwise_first {χ F e θ' ϑ tq : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (he : 0 ≤ e)
    (hF : -2 * e ≤ F) (hθ0 : 0 ≤ θ') (hθ : θ' ≤ ϑ) (htq0 : 0 ≤ tq) (htq : tq ≤ e) :
    -2 * e ≤ χ * F ∧ θ' * tq ≤ ϑ * e := by
  constructor
  · nlinarith
  · have h1 : θ' * tq ≤ θ' * e := mul_le_mul_of_nonneg_left htq hθ0
    have h2 : θ' * e ≤ ϑ * e := mul_le_mul_of_nonneg_right hθ he
    linarith

example : -2 * (1 : ℝ) ≤ 1 * 0 ∧ (1 : ℝ) * 1 ≤ 1 * 1 :=
  QB_pointwise_first (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl

/-- Lemma `lem:QB`, main.tex l.912 and l.915, first bound "`∫θ't³|p|² ≤ (ϑ+1)∫e_z`": with
`A = ∫χF`, `X = ∫θ't³|p|²`, `Y = ∫θ't³|q|²`, `E = ∫e_z`, Lemma `lem:QA` with `δ_Ω = 0` reads
`A + 2X = 2Y`; integrating `QB_pointwise_first` gives `A ≥ −2E` and `Y ≤ ϑE`. -/
theorem QB_first {A X Y E ϑ : ℝ} (hA : -2 * E ≤ A) (hid : A + 2 * X = 2 * Y)
    (hY : Y ≤ ϑ * E) : X ≤ (ϑ + 1) * E := by
  linarith

example : (0 : ℝ) ≤ (0 + 1) * 0 := QB_first (A := 0) (Y := 0) (by norm_num) (by norm_num) (by norm_num)

/-- Lemma `lem:QB`, main.tex l.915: "`|θ'(∂t)Y|² = θ'²t³|p̄+q|²`", from Lemma Q0(3)
`|∂t|² = t⁴|p̄+q|²` and `|Y|² = 1/t` (as `1 + |y|² = 1/t`, l.881). -/
theorem QB_identity {θ' t w2 dt2 Y2 : ℝ} (ht : t ≠ 0) (hdt : dt2 = t ^ 4 * w2) (hY : Y2 = 1 / t) :
    θ' ^ 2 * dt2 * Y2 = θ' ^ 2 * t ^ 3 * w2 := by
  subst hdt hY
  field_simp

example : (1 : ℝ) ^ 2 * (1 ^ 4 * 1) * (1 / 1) = 1 ^ 2 * 1 ^ 3 * 1 :=
  QB_identity one_ne_zero rfl rfl

/-- Lemma `lem:QB`, main.tex l.915, second part, pointwise: "`|θ∂Y|² ≤ e_z/τ₁²`" (from
Lemma Q0(1) `|∂Y|² ≤ e_z/t²`, `θ ≤ 1`, `t ≥ τ₁` where `θ > 0`) and
"`θ'²t³|p̄+q|² ≤ 2ϑθ't³|p|² + 2ϑ²e_z`" (from `|p̄+q|² ≤ 2|p|² + 2|q|²`, `0 ≤ θ' ≤ ϑ`,
`t³|q|² ≤ e_z`). -/
theorem QB_pointwise_second {θ θ' ϑ t τ₁ e Y2 p2 q2 w2 : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ'0 : 0 ≤ θ') (hθ' : θ' ≤ ϑ) (hτ : 0 < τ₁) (ht : τ₁ ≤ t) (he : 0 ≤ e)
    (hY0 : 0 ≤ Y2) (hY : Y2 ≤ e / t ^ 2) (hp : 0 ≤ p2) (hq0 : 0 ≤ q2)
    (hw : w2 ≤ 2 * p2 + 2 * q2) (hq : t ^ 3 * q2 ≤ e) :
    θ ^ 2 * Y2 ≤ e / τ₁ ^ 2 ∧ θ' ^ 2 * t ^ 3 * w2 ≤ 2 * ϑ * θ' * t ^ 3 * p2 + 2 * ϑ ^ 2 * e := by
  have htp : 0 < t := hτ.trans_le ht
  constructor
  · have h1 : θ ^ 2 ≤ 1 := by nlinarith
    have h2 : e / t ^ 2 ≤ e / τ₁ ^ 2 := by
      apply div_le_div_of_nonneg_left he (by positivity)
      exact pow_le_pow_left₀ hτ.le ht 2
    calc θ ^ 2 * Y2 ≤ 1 * Y2 := mul_le_mul_of_nonneg_right h1 hY0
      _ ≤ e / τ₁ ^ 2 := by linarith
  · have ht3 : 0 ≤ t ^ 3 := by positivity
    have a1 : θ' ^ 2 * t ^ 3 * w2 ≤ θ' ^ 2 * t ^ 3 * (2 * p2 + 2 * q2) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    have a2 : θ' ^ 2 * (t ^ 3 * p2) ≤ ϑ * θ' * (t ^ 3 * p2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    have a3 : θ' ^ 2 * (t ^ 3 * q2) ≤ ϑ ^ 2 * e := by
      have : θ' ^ 2 ≤ ϑ ^ 2 := pow_le_pow_left₀ hθ'0 hθ' 2
      exact mul_le_mul this hq (by positivity) (by positivity)
    nlinarith

example : (1 : ℝ) ^ 2 * 0 ≤ 0 / 1 ^ 2 ∧ (0 : ℝ) ^ 2 * 1 ^ 3 * 0 ≤ 2 * 0 * 0 * 1 ^ 3 * 0 + 2 * 0 ^ 2 * 0 :=
  QB_pointwise_second (θ := 1) (θ' := 0) (ϑ := 0) (t := 1) (τ₁ := 1) (e := 0) (Y2 := 0) (p2 := 0)
    (q2 := 0) (w2 := 0) (by norm_num) le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl le_rfl
    (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)

/-- Lemma `lem:QB`, main.tex l.912, "`∫|∂_zV_e|² ≤ K∫e_z` with `K = 2/τ₁² + 8ϑ² + 4ϑ`": with
`I = ∫|∂V|²`, `E = ∫e_z`, `X = ∫θ't³|p|²`, integrating `|a+b|² ≤ 2|a|² + 2|b|²` and
`QB_pointwise_second` gives `I ≤ 2E/τ₁² + 2(2ϑX + 2ϑ²E)`; with `QB_first`
(`X ≤ (ϑ+1)E`) the sum is `(2/τ₁² + 4ϑ(ϑ+1) + 4ϑ²)E = K E`. -/
theorem QB_K {I E X ϑ τ₁ : ℝ} (hϑ : 0 ≤ ϑ)
    (hI : I ≤ 2 * (E / τ₁ ^ 2) + 2 * (2 * ϑ * X + 2 * ϑ ^ 2 * E)) (hX : X ≤ (ϑ + 1) * E) :
    I ≤ Kfun τ₁ ϑ * E := by
  unfold Kfun
  have h1 : ϑ * X ≤ ϑ * ((ϑ + 1) * E) := mul_le_mul_of_nonneg_left hX hϑ
  have e : (2 / τ₁ ^ 2 + 8 * ϑ ^ 2 + 4 * ϑ) * E
      = 2 * (E / τ₁ ^ 2) + 4 * (ϑ * ((ϑ + 1) * E)) + 4 * ϑ ^ 2 * E := by ring
  rw [e]
  linarith

example : (0 : ℝ) ≤ Kfun 1 0 * 0 := QB_K (X := 0) le_rfl (by norm_num) (by norm_num)

/-- main.tex l.918, "Lemma QA also gives `∫χ tr g ≤ (4+2ϑ)∫e_z`": `tr g = 2(e_z + e_z̄)` and
`F = 2(e_z̄ − e_z)` give `χ tr g = χF + 4χe_z`; with `A = ∫χF = 2Y − 2X` (Lemma QA,
`δ = 0`), `X ≥ 0`, `Y ≤ ϑE` and `∫χe_z ≤ E`. -/
theorem QB_chi {Itr A Iχe X Y E ϑ : ℝ} (htr : Itr = A + 4 * Iχe) (hid : A + 2 * X = 2 * Y)
    (hX : 0 ≤ X) (hY : Y ≤ ϑ * E) (he : Iχe ≤ E) : Itr ≤ (4 + 2 * ϑ) * E := by
  nlinarith

example : (0 : ℝ) ≤ (4 + 2 * 0) * 0 :=
  QB_chi (A := 0) (Iχe := 0) (X := 0) (Y := 0) (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl

/-- The pointwise identity behind `QB_chi`: `χ·2(e + ē) = χ·2(ē − e) + 4χe`. -/
theorem trg_split (χ e eb : ℝ) : χ * (2 * (e + eb)) = χ * (2 * (eb - e)) + 4 * (χ * e) := by
  ring

/-! ## Part 3. Lemma `lem:QC` (l.921) and the fixed data (l.924) -/

/-- Lemma `lem:QC`, main.tex l.921, "the kernel `1/(π κ̄)` on `D_{2R}`, of `L¹` norm `4R`":
in polar coordinates `(1/π)∫_{D_{2R}} |κ|⁻¹ = (1/π)·2π·∫₀^{2R} dr = 4R`. (Young and the polar
integral are on paper.) -/
theorem QC_kernel (R : ℝ) : (1 / π) * (2 * π * (2 * R)) = 4 * R := by
  field_simp
  ring

/-- The radial integral of `lem:QC`: `∫₀^{2R} r·r⁻¹ dr = 2R` for `R ≥ 0`. -/
theorem QC_radial {R : ℝ} (hR : 0 ≤ R) : ∫ r in (0 : ℝ)..(2 * R), (1 : ℝ) = 2 * R := by
  simp

example : ∫ r in (0 : ℝ)..(2 * 1), (1 : ℝ) = 2 * 1 := QC_radial (by norm_num)

/-! ## Part 4. Proposition `prop:QD` (l.926 to 931) -/

/-- main.tex l.930, "On `D̄ = D̄_{R₂}`, `t_â(Φ) ≥ 1/50 > τ₂`": for `Φ = [â + κ̄ b̂]`,
`t_â(Φ) = 1/(1+|κ|²)` (on paper), and `|κ| ≤ R₂ < 7` gives `≥ 1/50 > 1/100 = τ₂`. -/
theorem QD_tA {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 7) : 1 / 50 ≤ 1 / (1 + r ^ 2) ∧ (1 / 100 : ℝ) < 1 / 50 := by
  refine ⟨one_div_le_one_div_of_le (by positivity) (by nlinarith), by norm_num⟩

example : 1 / 50 ≤ 1 / (1 + (7 : ℝ) ^ 2) ∧ (1 / 100 : ℝ) < 1 / 50 := QD_tA (by norm_num) le_rfl

/-- main.tex l.930, "`‖S_j‖²_{L²(D)} ≤ 392πK_aT_j`": Lemma QC gives `‖S‖² ≤ (4R)²‖f‖²` with
`R = R₂ < 7`, and Lemma QB gives `‖f‖² = ∫_D|∂V^a|² ≤ K_aπT/2`; `16·49/2 = 392`. -/
theorem QD_S {S2 R f2 Ka T : ℝ} (hR0 : 0 ≤ R) (hR : R < 7) (hS : S2 ≤ (4 * R) ^ 2 * f2)
    (hf0 : 0 ≤ f2) (hf : f2 ≤ Ka * π * T / 2) : S2 ≤ 392 * π * Ka * T := by
  have h1 : (4 * R) ^ 2 ≤ 784 := by nlinarith
  have h2 : (4 * R) ^ 2 * f2 ≤ 784 * f2 := mul_le_mul_of_nonneg_right h1 hf0
  nlinarith

example : (0 : ℝ) ≤ 392 * π * 0 * 0 :=
  QD_S (R := 0) (f2 := 0) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)

/-- main.tex l.930, "by the mean value property on discs of radius `1/2`, uniformly on
`D̄_{5.5}`": `5.5 + 1/2 = 6 < R₂`. -/
theorem QD_mean_value_radius {R₂ : ℝ} (h : 6 < R₂) : (5.5 : ℝ) + 1 / 2 < R₂ := by
  norm_num; linarith

example : (5.5 : ℝ) + 1 / 2 < 6.5 := QD_mean_value_radius (by norm_num)

/-- main.tex l.930, "On `B_j` ... `|S_j| ≥ 1/2` and `‖P̃_j − [h_j]‖² ≤ 2 ≤ 8|S_j|²`"
(`‖P − P'‖² ≤ 2` for rank one projectors is on paper). -/
theorem QD_onB {S : ℝ} (h : 1 / 2 ≤ S) : (2 : ℝ) ≤ 8 * S ^ 2 := by nlinarith

example : (2 : ℝ) ≤ 8 * (1 / 2) ^ 2 := QD_onB le_rfl

/-- main.tex l.930, "Off `B_j` ... (Q11) gives `‖P̃_j − [h_j]‖² ≤ 8|S_j|²`": (Q11) with
`u = h + S`, `v = h` gives `‖[u] − [v]‖ ≤ √2|S|/|h|`, and `|h| ≥ 1/2`. -/
theorem QD_offB {S h : ℝ} (hh : 1 / 2 ≤ h) : (√2 * S / h) ^ 2 ≤ 8 * S ^ 2 := by
  have hp : 0 < h := by linarith
  rw [div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by positivity)]
  have : (1 : ℝ) / 4 ≤ h ^ 2 := by nlinarith
  nlinarith [sq_nonneg S]

example : (√2 * 1 / 1) ^ 2 ≤ 8 * (1 : ℝ) ^ 2 := QD_offB (by norm_num)

/-- main.tex l.927 and l.930, "Integrate", "`C_B = 3136πK_a`": `∫‖P̃ − [h]‖² ≤ 8∫|S|²
≤ 8·392πK_aT = 3136πK_aT`. -/
theorem QD_CB {I S2 Ka T : ℝ} (hI : I ≤ 8 * S2) (hS : S2 ≤ 392 * π * Ka * T) :
    I ≤ 3136 * π * Ka * T := by
  linarith

example : (0 : ℝ) ≤ 3136 * π * 0 * 0 := QD_CB (S2 := 0) (by norm_num) (by norm_num)

/-- main.tex l.927, "`C_B = 3136πK_a ≤ 1.35×10¹⁰`", and the referee value l.965
"`C_B ≤ 1.3415×10¹⁰`", for `0 ≤ K_a ≤ 1361600`. The bound `1.3415×10¹⁰` is tight: at
`K_a = 1361600`, `C_B = 1.34145...×10¹⁰ > 1.3414×10¹⁰` (`CB_exact_lower`). -/
theorem CB_bounds {Ka : ℝ} (h0 : 0 ≤ Ka) (h : Ka ≤ 1361600) :
    3136 * π * Ka ≤ 1.3415e10 ∧ 3136 * π * Ka ≤ 1.35e10 := by
  have hp := pi_lt_d4
  have h1 : π * Ka ≤ 3.1416 * 1361600 :=
    mul_le_mul hp.le h h0 (by norm_num)
  constructor <;> nlinarith

example : 3136 * π * 1361600 ≤ 1.3415e10 ∧ 3136 * π * 1361600 ≤ 1.35e10 :=
  CB_bounds (by norm_num) le_rfl

/-- The exact `C_B` at `K_a = 1361600` lies in `(1.3414×10¹⁰, 1.3415×10¹⁰]`. -/
theorem CB_exact_lower : (1.3414e10 : ℝ) < 3136 * π * 1361600 := by
  have := pi_gt_d4
  nlinarith

/-! ## Part 5. `G_α` and Lemma `lem:QZ` (l.933 to 940) -/

/-- main.tex l.933, "which for `α ≠ 0` are `α` and `0` in `D_4`": `|α| ≤ 3.2 < 4`. -/
theorem QZ_poles_in_D4 {a : ℝ} (h : a ≤ 3.2) : a < 4 := by linarith

example : (3.2 : ℝ) < 4 := QZ_poles_in_D4 le_rfl

/-- main.tex l.939, "the segment from `λκ` to `λ(κ−α)` stays in `|w| ≤ 5.45`": on `Q̄_j`,
`λκ` lies in the square `[−π, π]²`, so `|λκ| ≤ √2π`, and `|λα| ≤ 3.2λ ≤ 1`;
`√2π + 1 ≤ 5.45 ≤ 5.5 < 2π` (`ζ_r` holomorphic in `|z| < 2π`, l.881). -/
theorem QZ_segment {x y : ℝ} (hx : x ^ 2 ≤ π ^ 2) (hy : y ^ 2 ≤ π ^ 2) :
    √(x ^ 2 + y ^ 2) ≤ √2 * π ∧ √2 * π + 1 ≤ 5.45 ∧ (5.45 : ℝ) ≤ 5.5 ∧ (5.5 : ℝ) < 2 * π := by
  have hs2 : √2 ≤ 1.4143 := (sqrt_le_left (by norm_num)).2 (by norm_num)
  have hp := pi_lt_d4
  have hp' := pi_gt_d4
  refine ⟨?_, ?_, by norm_num, by linarith⟩
  · have e : √2 * π = √(2 * π ^ 2) := by
      rw [sqrt_mul (by norm_num), sqrt_sq pi_pos.le]
    rw [e]
    exact sqrt_le_sqrt (by linarith)
  · have : √2 * π ≤ 1.4143 * 3.1416 := mul_le_mul hs2 hp.le pi_pos.le (by norm_num)
    linarith

example : √((0 : ℝ) ^ 2 + 0 ^ 2) ≤ √2 * π ∧ √2 * π + 1 ≤ 5.45 ∧ (5.45 : ℝ) ≤ 5.5 ∧ (5.5 : ℝ) < 2 * π :=
  QZ_segment (by nlinarith [pi_pos]) (by nlinarith [pi_pos])

/-- main.tex l.936, "`E_α` antiholomorphic on `|κ| < 5.2/λ_j`": then `|λκ| < 5.2` and
`|λ(κ−α)| < 5.2 + 3.2λ ≤ 6.2 < 2π`, so `ζ_r` is holomorphic along the way. -/
theorem QZ_E_domain : (5.2 : ℝ) + 1 < 2 * π := by
  have := pi_gt_d2; linarith

/-- main.tex l.939, "For `|κ| ≥ 4`, `|κ−α| ≥ |κ|/5`", for `|α| ≤ 3.2`. Sharp: equality at
`κ = 4`, `α = 3.2` (`QZ_far_sharp`). -/
theorem QZ_far (κ α : ℂ) (hk : 4 ≤ ‖κ‖) (ha : ‖α‖ ≤ 3.2) : ‖κ‖ / 5 ≤ ‖κ - α‖ := by
  have := norm_sub_norm_le κ α
  linarith

example : ‖(4 : ℂ)‖ / 5 ≤ ‖(4 : ℂ) - 0‖ := QZ_far 4 0 (by simp) (by simp; norm_num)

/-- Equality witness for `QZ_far`. -/
theorem QZ_far_sharp : ‖(4 : ℂ)‖ / 5 = ‖(4 : ℂ) - (3.2 : ℝ)‖ := by
  have : (4 : ℂ) - ((3.2 : ℝ) : ℂ) = ((0.8 : ℝ) : ℂ) := by push_cast; norm_num
  rw [this, Complex.norm_real]
  norm_num

/-- main.tex l.936, the rational part of `G_α`: `1/(κ−α) − 1/κ = α/(κ(κ−α))` (its modulus is
`|α|/(|κ||κ−α|)`). -/
theorem QZ_rational (κ α : ℂ) (hk : κ ≠ 0) (hka : κ - α ≠ 0) :
    1 / (κ - α) - 1 / κ = α / (κ * (κ - α)) := by
  field_simp
  ring

example : 1 / ((2 : ℂ) - 1) - 1 / 2 = 1 / (2 * (2 - 1)) :=
  QZ_rational 2 1 (by norm_num) (by norm_num)

/-- main.tex l.936 and l.939, "`sup_A|G_α| ≤ 1 + 3.2K_ζλ_j²`", rational part: on
`A = {4 ≤ |κ| ≤ 5}`, `|α|/(|κ||κ−α|) ≤ 3.2/(|κ|·|κ|/5) ≤ 3.2·5/16 = 1` (`m = |κ − α|`,
`m ≥ |κ|/5` by `QZ_far`). Sharp at `|κ| = 4`, `|α| = 3.2`, `m = 4/5`. -/
theorem QZ_supA_rational {a r m : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 3.2) (hr : 4 ≤ r) (hm : r / 5 ≤ m) :
    a / (r * m) ≤ 1 := by
  have hm0 : 0 < m := by linarith
  have hrm : 16 / 5 ≤ r * m := by nlinarith
  rw [div_le_one (by linarith)]
  linarith

example : (3.2 : ℝ) / (4 * (4 / 5)) ≤ 1 := QZ_supA_rational (by norm_num) le_rfl le_rfl le_rfl

/-- Equality in `QZ_supA_rational`. -/
theorem QZ_supA_sharp : (3.2 : ℝ) / (4 * (4 / 5)) = 1 := by norm_num

/-- main.tex l.936, "`sup_A|G_α| ≤ 1 + 3.2K_ζλ_j²`", assembly: `|G_α| ≤ |rational part| + |E_α|`,
rational part `≤ 1`, `|E_α| ≤ K_ζ|α|λ²` and `|α| ≤ 3.2`. -/
theorem QZ_supA {g rat E K a lam : ℝ} (hg : g ≤ rat + E) (hrat : rat ≤ 1)
    (hE : E ≤ K * a * lam ^ 2) (ha : a ≤ 3.2) (hK : 0 ≤ K) : g ≤ 1 + 3.2 * K * lam ^ 2 := by
  have : K * a * lam ^ 2 ≤ K * 3.2 * lam ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg lam)
    exact mul_le_mul_of_nonneg_left ha hK
  linarith

example : (1 : ℝ) ≤ 1 + 3.2 * 0 * 1 ^ 2 :=
  QZ_supA (rat := 1) (E := 0) (a := 0) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl

/-- main.tex l.939, the radial integral in "`∫_{|κ|>4}|α|²|κ|⁻²|κ−α|⁻² ≤ 3.2²·25π/16`":
`∫₄^∞ r⁻³ dr = 1/32` (the integrand is `≤ 25|α|²|κ|⁻⁴` by `QZ_far`, and in polar
coordinates `∫_{|κ|>4}|κ|⁻⁴ = 2π∫₄^∞ r⁻³ dr`; the polar step is on paper). -/
theorem QZ_radial : ∫ r in Set.Ioi (4 : ℝ), r ^ (-3 : ℝ) = 1 / 32 := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  rw [show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg (by norm_num), Real.rpow_two]
  norm_num

/-- main.tex l.939, "`≤ 3.2²·25π/16`": `|α|²·25·2π·(1/32) ≤ 3.2²·25π/16`, and
`3.2²·25π/16 = 16π`. -/
theorem QZ_L2_rational {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 3.2) :
    a ^ 2 * 25 * (2 * π * (1 / 32)) ≤ 3.2 ^ 2 * 25 * π / 16 ∧
      (3.2 : ℝ) ^ 2 * 25 * π / 16 = 16 * π := by
  have h2 : a ^ 2 ≤ 3.2 ^ 2 := pow_le_pow_left₀ h0 h 2
  have h3 : a ^ 2 * π ≤ 3.2 ^ 2 * π := mul_le_mul_of_nonneg_right h2 pi_pos.le
  constructor
  · nlinarith
  · ring

example : (3.2 : ℝ) ^ 2 * 25 * (2 * π * (1 / 32)) ≤ 3.2 ^ 2 * 25 * π / 16 ∧
    (3.2 : ℝ) ^ 2 * 25 * π / 16 = 16 * π := QZ_L2_rational (by norm_num) le_rfl

/-- main.tex l.936, the constant `7.1` in "`‖G_α‖_{L²(Q_j∖D_4)} ≤ 7.1 + 21K_ζλ_j`":
`√(16π) ≤ 7.1` (in fact `√(16π) = 7.0898...`). -/
theorem QZ_sqrt16pi : √(16 * π) ≤ 7.1 := by
  rw [sqrt_le_left (by norm_num)]
  have := pi_lt_d2
  nlinarith

/-- main.tex l.936, the term `21K_ζλ_j`: `‖E_α‖_{L²(Q_j)} ≤ K_ζ|α|λ²·|Q_j|^{1/2}` with
`|Q_j|^{1/2} = 2π/λ`, so `≤ 6.4πK_ζλ ≤ 21K_ζλ` (`6.4π = 20.106...`). -/
theorem QZ_E_L2 {K a lam : ℝ} (hl : 0 < lam) (hK : 0 ≤ K) (ha0 : 0 ≤ a) (ha : a ≤ 3.2) :
    K * a * lam ^ 2 * (2 * π / lam) ≤ 21 * K * lam := by
  have e : K * a * lam ^ 2 * (2 * π / lam) = (2 * π) * (a * (K * lam)) := by
    field_simp
  rw [e]
  have hu : 0 ≤ K * lam := by positivity
  have h1 : a * (K * lam) ≤ 3.2 * (K * lam) := mul_le_mul_of_nonneg_right ha hu
  have h2 : (2 * π) * (a * (K * lam)) ≤ (2 * π) * (3.2 * (K * lam)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (2 * π * 3.2) * (K * lam) ≤ 21 * (K * lam) :=
    mul_le_mul_of_nonneg_right (by linarith [pi_lt_d2]) hu
  nlinarith

example : (0 : ℝ) * 0 * 1 ^ 2 * (2 * π / 1) ≤ 21 * 0 * 1 :=
  QZ_E_L2 (by norm_num) le_rfl le_rfl (by norm_num)

/-- main.tex l.936, assembly of "`‖G_α‖_{L²(Q_j∖D_4)} ≤ 7.1 + 21K_ζλ_j`": Minkowski (on
paper) gives `‖G_α‖ ≤ √(16π) + ‖E_α‖`. -/
theorem QZ_L2 {g Enorm K lam : ℝ} (hg : g ≤ √(16 * π) + Enorm) (hE : Enorm ≤ 21 * K * lam) :
    g ≤ 7.1 + 21 * K * lam := by
  have := QZ_sqrt16pi
  linarith

example : √(16 * π) ≤ 7.1 + 21 * 0 * 0 := QZ_L2 (Enorm := 0) (by simp) (by norm_num)

/-! ## Part 6. Proposition `prop:QE` (l.942 to 947) -/

/-- main.tex l.946, "`t_b̂ > 0.92 > σ₂` on `∂Ω`": for `Φ = [â + κ̄b̂]`,
`t_b̂(Φ) = |κ|²/(1+|κ|²)` (on paper), and on `|κ| = R₁ > 3.5` this is
`≥ 12.25/13.25 = 0.9245... > 0.92 > 1/2`. -/
theorem QE_tB {r : ℝ} (h : 3.5 ≤ r) : (0.92 : ℝ) < r ^ 2 / (1 + r ^ 2) ∧ (1 / 2 : ℝ) < 0.92 := by
  refine ⟨?_, by norm_num⟩
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

example : (0.92 : ℝ) < 3.5 ^ 2 / (1 + 3.5 ^ 2) ∧ (1 / 2 : ℝ) < 0.92 := QE_tB le_rfl

/-- main.tex l.943 and l.946, "`Ω ⊃ Q_j ∖ D_4`": `R₁ < 4`. Also the source value
`12.25/13.25 > 0.92`. -/
theorem QE_numbers : (12.25 : ℝ) / 13.25 > 0.92 := by norm_num

/-! ## Part 7. Proof of Theorem Q (l.949 to 963) -/

/-- main.tex l.949, "`E(P̃_j; D_8) ≤ 2π(1+T_j)`": on the torus `∫F = 2π` (`C = 1`) with
`F = 2(e_z̄ − e_z)` and `∫e_z = πT/2` give `∫tr g = 2∫(e_z + e_z̄) = 2π(1+T)` (and
`E(·; D_8) ≤ ∫_Tor tr g` once `D_8` embeds, `8λ < π`). -/
theorem thmQ_energy {ez ezb T : ℝ} (hF : 2 * (ezb - ez) = 2 * π) (hT : ez = π * T / 2) :
    2 * (ez + ezb) = 2 * π * (1 + T) := by
  linarith

example : 2 * (0 + π) = 2 * π * (1 + 0) :=
  thmQ_energy (by ring) (by ring)

/-- main.tex l.955, "`|V_b̂(P) − V_b̂(P')| ≤ 52‖P − P'‖`". The paper gives no derivation; this is
our reconstruction of the constant, not a statement of the paper. Along the matrix segment
`M_s = (1−s)P + sP'`, `V(M) = θ(t)Me/t`, `t = ⟨e,Me⟩`, one has `|Me| ≤ 1`,
`|dt|, |(dM)e| ≤ ‖P' − P‖ =: δ`, and `θ = θ' = 0` where `t < σ₁ = 1/4`, `θ' ≤ ϑ ≤ 8`. Then
`|dV| ≤ θ'|dt||Me|/t + θ|(dM)e|/t + θ|Me||dt|/t² ≤ (32 + 4 + 16)δ = 52δ`, i.e.
`52 = ϑ/σ₁ + 1/σ₁ + 1/σ₁²`. The segment and the mean value step are on paper. -/
theorem lip52_reconstruction {θ θ' t m dt dm δ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ'0 : 0 ≤ θ') (hθ' : θ' ≤ 8) (ht : 1 / 4 ≤ t) (hm0 : 0 ≤ m) (hm : m ≤ 1)
    (hdt0 : 0 ≤ dt) (hdt : dt ≤ δ) (hdm0 : 0 ≤ dm) (hdm : dm ≤ δ) :
    θ' * dt * m / t + θ * dm / t + θ * m * dt / t ^ 2 ≤ 52 * δ := by
  have htp : 0 < t := by linarith
  have hu0 : 0 ≤ 1 / t := by positivity
  have hu : 1 / t ≤ 4 := by
    rw [div_le_iff₀ htp]; linarith
  have hu2 : (1 / t) ^ 2 ≤ 16 := by
    have := pow_le_pow_left₀ hu0 hu 2; norm_num at this ⊢; linarith
  have e1 : θ' * dt * m / t = θ' * dt * m * (1 / t) := by ring
  have e2 : θ * dm / t = θ * dm * (1 / t) := by ring
  have e3 : θ * m * dt / t ^ 2 = θ * m * dt * (1 / t) ^ 2 := by ring
  rw [e1, e2, e3]
  have hδ : 0 ≤ δ := hdt0.trans hdt
  have b1 : θ' * dt * m ≤ 8 * δ * 1 := mul3_le hθ'0 hdt0 hm0 hθ' hdt hm
  have b2 : θ * dm * 1 ≤ 1 * δ * 1 := mul3_le hθ0 hdm0 zero_le_one hθ1 hdm le_rfl
  have b3 : θ * m * dt ≤ 1 * 1 * δ := mul3_le hθ0 hm0 hdt0 hθ1 hm hdt
  have c1 : θ' * dt * m * (1 / t) ≤ (8 * δ * 1) * 4 :=
    mul_le_mul b1 hu hu0 (by positivity)
  have c2 : θ * dm * (1 / t) ≤ (1 * δ * 1) * 4 := by
    have := mul_le_mul b2 hu hu0 (by positivity); simpa using this
  have c3 : θ * m * dt * (1 / t) ^ 2 ≤ (1 * 1 * δ) * 16 :=
    mul_le_mul b3 hu2 (by positivity) (by positivity)
  linarith

example : (0 : ℝ) * 0 * 0 / 1 + 0 * 0 / 1 + 0 * 0 * 0 / 1 ^ 2 ≤ 52 * 0 :=
  lip52_reconstruction le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl le_rfl le_rfl le_rfl

/-- The arithmetic of the reconstruction: `ϑ/σ₁ + 1/σ₁ + 1/σ₁² = 52` at `ϑ = 8`, `σ₁ = 1/4`. -/
theorem lip52_value : (8 : ℝ) / (1 / 4) + 1 / (1 / 4) + 1 / (1 / 4) ^ 2 = 52 := by norm_num

/-- main.tex l.955, "On `A`, `V_b̂([h_j]) = H`": this needs `θ = 1` at `t_b̂([h_j])` on `A`, i.e.
`t ≥ σ₂ = 1/2`; in the limit `t_b̂(Φ) = |κ|²/(1+|κ|²) ≥ 16/17 > 1/2` for `|κ| ≥ 4`. (Implicit
in the paper.) Also `|A| = π(5² − 4²) = 9π`. -/
theorem step3_numbers {r : ℝ} (h : 4 ≤ r) :
    (16 : ℝ) / 17 ≤ r ^ 2 / (1 + r ^ 2) ∧ (1 / 2 : ℝ) < 16 / 17 ∧ π * (5 ^ 2 - 4 ^ 2) = 9 * π := by
  refine ⟨?_, by norm_num, by ring⟩
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

example : (16 : ℝ) / 17 ≤ 4 ^ 2 / (1 + 4 ^ 2) ∧ (1 / 2 : ℝ) < 16 / 17 ∧ π * (5 ^ 2 - 4 ^ 2) = 9 * π :=
  step3_numbers le_rfl

/-- main.tex l.955, "`∫_A|V^b_j − H| ≤ 52(9π)^{1/2}(C_BT_j)^{1/2}`": with `I₁ = ∫_A|V^b − H|`,
`J = ∫_A‖P̃ − [h]‖`, `I₂ = ∫_{D_{5.5}}‖P̃ − [h]‖²`: the Lipschitz bound gives `I₁ ≤ 52J`,
Cauchy Schwarz (on paper) `J ≤ |A|^{1/2}I₂^{1/2}` with `|A| = 9π` and `A ⊂ D_{5.5}`, and
Proposition QD `I₂ ≤ C_BT`. -/
theorem step3 {I1 J I2 CB T : ℝ} (h1 : I1 ≤ 52 * J) (h2 : J ≤ √(9 * π) * √I2)
    (h3 : I2 ≤ CB * T) : I1 ≤ 52 * √(9 * π) * √(CB * T) := by
  have : √(9 * π) * √I2 ≤ √(9 * π) * √(CB * T) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt h3) (sqrt_nonneg _)
  nlinarith

example : (0 : ℝ) ≤ 52 * √(9 * π) * √(0 * 0) :=
  step3 (J := 0) (I2 := 0) (by norm_num) (by simp) (by norm_num)

/-- main.tex l.959, the `E_α(κ₀)` term, absorbed in the `+1` of `C_H`: with Lemma QZ
`|E_α(κ₀)| ≤ 3.2K_ζλ²`, Theorem R `λ² ≤ T/c_N` (so `λ² ≤ λ(T/c_N)^{1/2}`), and the "large `j`"
condition `π|ρ|·3.2K_ζλ ≤ c_N^{1/2}` (true for large `j` since `λ_j → 0`, `ρ → â`):
`π|ρ||E_α(κ₀)| ≤ T^{1/2}`. -/
theorem step5_Eterm {rho K lam T cN E : ℝ} (hrho : 0 ≤ rho) (hK : 0 ≤ K) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (hcN : 0 < cN) (hE0 : 0 ≤ E) (hE : E ≤ 3.2 * K * lam ^ 2)
    (hR : lam ^ 2 ≤ T / cN) (hsmall : π * rho * (3.2 * K * lam) ≤ √cN) :
    π * rho * E ≤ √T := by
  have hl : lam ≤ √(T / cN) := by
    calc lam = √(lam ^ 2) := (sqrt_sq hlam).symm
      _ ≤ √(T / cN) := sqrt_le_sqrt hR
  have hc : 0 ≤ π * rho := by positivity
  have h1 : π * rho * E ≤ π * rho * (3.2 * K * lam ^ 2) := mul_le_mul_of_nonneg_left hE hc
  have h2 : π * rho * (3.2 * K * lam ^ 2) = (π * rho * (3.2 * K * lam)) * lam := by ring
  have h3 : (π * rho * (3.2 * K * lam)) * lam ≤ √cN * √(T / cN) :=
    mul_le_mul hsmall hl hlam (sqrt_nonneg _)
  have h4 : √cN * √(T / cN) = √T := by
    rw [← sqrt_mul hcN.le]; congr 1; field_simp
  linarith

example : π * 0 * 0 ≤ √0 :=
  step5_Eterm (K := 0) (lam := 0) (cN := 1) le_rfl le_rfl le_rfl le_rfl one_pos le_rfl
    (by norm_num) (by norm_num) (by simp)

/-- main.tex l.959, "`|H_r(α) − H_r(0)| ≤ C_HT_j^{1/2}` with
`C_H = (104(9π)^{1/2}C_B^{1/2} + 8(πK_b/2)^{1/2} + 1)/π`". From Step 4 (on paper)
`π|H_r(α) − H_r(0)| ≤ X + Y + Z` with `X = |∫_AV^bG_α∂η|`, `Y = |∫_A(H − V^b)G_α∂η|`,
`Z = π|ρ||E_α(κ₀)|`. Prop QE(ii): `X ≤ ‖G_α‖(K_bπT/2)^{1/2}`; Lemma QZ with the "large `j`"
condition `7.1 + 21K_ζλ ≤ 8`: `‖G_α‖ ≤ 8`. `|∂η| ≤ 1` and Lemma QZ with `1 + 3.2K_ζλ² ≤ 2`:
`Y ≤ 2∫_A|V^b − H|`, and Step 3. `Z ≤ T^{1/2}` by `step5_Eterm`. So `104 = 2·52`. -/
theorem step5 {d X Y Z g2 sG IVH CB Kb T : ℝ} (hsplit : π * d ≤ X + Y + Z)
    (hX : X ≤ g2 * √(Kb * π * T / 2)) (hg2 : g2 ≤ 8)
    (hY : Y ≤ sG * IVH) (hsG : sG ≤ 2) (hIVH0 : 0 ≤ IVH)
    (hIVH : IVH ≤ 52 * √(9 * π) * √(CB * T)) (hZ : Z ≤ √T)
    (hT : 0 ≤ T) (hCB : 0 ≤ CB) (hKb : 0 ≤ Kb) :
    d ≤ (104 * √(9 * π) * √CB + 8 * √(π * Kb / 2) + 1) / π * √T := by
  have eX : √(Kb * π * T / 2) = √(π * Kb / 2) * √T := by
    rw [← sqrt_mul (by positivity)]; congr 1; ring
  have eY : √(CB * T) = √CB * √T := sqrt_mul hCB T
  have hX' : X ≤ 8 * (√(π * Kb / 2) * √T) := by
    rw [eX] at hX
    exact hX.trans (mul_le_mul_of_nonneg_right hg2 (by positivity))
  have hY' : Y ≤ 2 * IVH := hY.trans (mul_le_mul_of_nonneg_right hsG hIVH0)
  rw [eY] at hIVH
  rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
  nlinarith

example : (0 : ℝ) ≤ (104 * √(9 * π) * √0 + 8 * √(π * 0 / 2) + 1) / π * √0 :=
  step5 (X := 0) (Y := 0) (Z := 0) (g2 := 0) (sG := 0) (IVH := 0) (by simp)
    (by simp) (by norm_num) (by simp) (by norm_num) le_rfl (by simp) (by simp) le_rfl le_rfl le_rfl

/-- main.tex l.959, "`C_H ≤ 2.04×10⁷`", and the referee value l.965 "`C_H ≤ 2.0388×10⁷`", with
the exact chain `C_B = 3136πK_a`, `0 ≤ K_a ≤ 1361600`, `0 ≤ K_b ≤ 576`. Note
`(9π)^{1/2}(3136πK_a)^{1/2} = 168π K_a^{1/2}`, so `C_H = 17472K_a^{1/2} + (8(πK_b/2)^{1/2} + 1)/π`
(`= 2.03877...×10⁷` at the maxima). Not derivable from the rounded `C_B ≤ 1.35×10¹⁰`, see
`CH_from_rounded_CB_gt`. -/
theorem CH_exact_le {Ka Kb : ℝ} (ha0 : 0 ≤ Ka) (ha : Ka ≤ 1361600) (hb0 : 0 ≤ Kb) (hb : Kb ≤ 576) :
    (104 * √(9 * π) * √(3136 * π * Ka) + 8 * √(π * Kb / 2) + 1) / π ≤ 2.0388e7 := by
  have hp := pi_lt_d4
  have hp' := pi_gt_d4
  have e1 : √(9 * π) * √(3136 * π * Ka) = 168 * π * √Ka := by
    rw [← sqrt_mul (by positivity),
      show 9 * π * (3136 * π * Ka) = (168 * π) ^ 2 * Ka by ring,
      sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have hsa : √Ka ≤ 1166.8762 := (sqrt_le_left (by norm_num)).2 (by nlinarith)
  have hsb : √(π * Kb / 2) ≤ 30.08 := by
    rw [sqrt_le_left (by norm_num)]
    have : π * Kb ≤ 3.1416 * 576 := mul_le_mul hp.le hb hb0 (by norm_num)
    nlinarith
  rw [div_le_iff₀ pi_pos]
  have e2 : 104 * √(9 * π) * √(3136 * π * Ka) = 17472 * (π * √Ka) := by
    rw [mul_assoc, e1]; ring
  rw [e2]
  have : π * √Ka ≤ π * 1166.8762 := mul_le_mul_of_nonneg_left hsa pi_pos.le
  nlinarith

example : (104 * √(9 * π) * √(3136 * π * 1361600) + 8 * √(π * 576 / 2) + 1) / π ≤ 2.0388e7 :=
  CH_exact_le (by norm_num) le_rfl (by norm_num) le_rfl

/-- Rounding finding for main.tex l.927 and l.959: inserting the *printed* bound
`C_B = 1.35×10¹⁰` into the formula for `C_H` gives more than `2.04×10⁷` (about `2.0453×10⁷`),
already from its first term. So "`C_H ≤ 2.04×10⁷`" needs the exact `C_B = 3136πK_a`
(`CH_exact_le`), not the rounded `C_B ≤ 1.35×10¹⁰`. -/
theorem CH_from_rounded_CB_gt : 2.04e7 * π < 104 * √(9 * π) * √(1.35e10) := by
  have hs : √π * √π = π := mul_self_sqrt pi_pos.le
  have h9 : √(9 * π) = 3 * √π := by
    rw [sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have ha : √π < 1.7725 := by
    rw [sqrt_lt' (by norm_num)]; have := pi_lt_d4; nlinarith
  have hapos : 0 < √π := sqrt_pos.2 pi_pos
  have hb : (116189 : ℝ) < √(1.35e10) := by
    rw [lt_sqrt (by norm_num)]; norm_num
  rw [h9]
  have hpos : 0 < 312 * √(1.35e10) - 2.04e7 * √π := by linarith
  have key : 2.04e7 * (√π * √π) < 104 * (3 * √π) * √(1.35e10) := by
    nlinarith [mul_pos hapos hpos]
  rwa [hs] at key

/-- Rounding finding for main.tex l.965: the referee's rounded `C_B = 1.3415×10¹⁰` inserted in the
formula for `C_H` already gives more than `2.0388×10⁷` from its first term
(`2.03880174...×10⁷`); the referee's `C_H ≤ 2.0388×10⁷` holds for the exact `C_B` only. -/
theorem CH_from_referee_CB_gt : 2.0388e7 * π < 104 * √(9 * π) * √(1.3415e10) := by
  have hs : √π * √π = π := mul_self_sqrt pi_pos.le
  have h9 : √(9 * π) = 3 * √π := by
    rw [sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have ha : √π < 1.772454 := by
    rw [sqrt_lt' (by norm_num)]; have := pi_lt_d20; nlinarith
  have hapos : 0 < √π := sqrt_pos.2 pi_pos
  have hb : (115823.14 : ℝ) < √(1.3415e10) := by
    rw [lt_sqrt (by norm_num)]; norm_num
  rw [h9]
  have hpos : 0 < 312 * √(1.3415e10) - 2.0388e7 * √π := by linarith
  have key : 2.0388e7 * (√π * √π) < 104 * (3 * √π) * √(1.3415e10) := by
    nlinarith [mul_pos hapos hpos]
  rwa [hs] at key

/-- main.tex l.961, Step 6, "`|ε_j| ≤ 3.3C_HT_j^{1/2}`": `ε_j = \overline{(κ−κ₀)}(H_r(κ) − H_r(0))`
(on paper), `|κ| ≤ 3.2`, `|κ₀| ≤ 0.1` for large `j` (`κ₀ → 0`), so `|κ − κ₀| ≤ 3.3`. -/
theorem step6_eps (κ κ₀ : ℂ) {b CH T : ℝ} (hk : ‖κ‖ ≤ 3.2) (hk0 : ‖κ₀‖ ≤ 0.1) (hb0 : 0 ≤ b)
    (hb : b ≤ CH * √T) : ‖κ - κ₀‖ ≤ 3.3 ∧ ‖κ - κ₀‖ * b ≤ 3.3 * (CH * √T) := by
  have h1 : ‖κ - κ₀‖ ≤ 3.3 := by
    have := norm_sub_le κ κ₀; linarith
  exact ⟨h1, mul_le_mul h1 hb hb0 (by norm_num)⟩

example : ‖(0 : ℂ) - 0‖ ≤ 3.3 ∧ ‖(0 : ℂ) - 0‖ * 0 ≤ 3.3 * (0 * √0) :=
  step6_eps 0 0 (by simp; norm_num) (by simp; norm_num) le_rfl (by simp)

/-- main.tex l.961, "`‖[h_j] − L̃_j‖ ≤ 2√2·3.3C_HT_j^{1/2}` on `D_{3.2}` by (Q11)": (Q11) gives
`≤ √2|ε|/|ℓ|` and `|ℓ| ≥ 1/2`. Also `(2√2·3.3)² = 8·3.3²`. -/
theorem step6_proj {e l : ℝ} (hl : 1 / 2 ≤ l) (he : 0 ≤ e) :
    √2 * e / l ≤ 2 * √2 * e ∧ (2 * √2 * 3.3) ^ 2 = 8 * (3.3 : ℝ) ^ 2 := by
  have hlp : 0 < l := by linarith
  constructor
  · rw [div_le_iff₀ hlp]
    have : 0 ≤ √2 * e := by positivity
    nlinarith
  · rw [mul_pow, mul_pow, sq_sqrt (by norm_num)]; norm_num

example : √2 * 0 / 1 ≤ 2 * √2 * 0 ∧ (2 * √2 * 3.3) ^ 2 = 8 * (3.3 : ℝ) ^ 2 :=
  step6_proj (by norm_num) le_rfl

/-- main.tex l.961, "`∫_{D_{3.2}}‖P̃_j − L̃_j‖² ≤ (2C_B + 2π·3.2²·8·3.3²C_H²)T_j`": with
`‖P̃ − L̃‖² ≤ 2‖P̃ − [h]‖² + 2‖[h] − L̃‖²` integrated over `D_{3.2} ⊂ D_{5.5}`, Prop QD
(`I₁ ≤ C_BT`) and the pointwise bound of `step6_proj` over a disc of area `π·3.2²`. -/
theorem step6_assembly {I I1 I2 CB CH T : ℝ} (hT : 0 ≤ T) (hI : I ≤ 2 * I1 + 2 * I2)
    (h1 : I1 ≤ CB * T) (h2 : I2 ≤ π * 3.2 ^ 2 * (2 * √2 * 3.3 * CH * √T) ^ 2) :
    I ≤ (2 * CB + 2 * π * 3.2 ^ 2 * 8 * 3.3 ^ 2 * CH ^ 2) * T := by
  have e : (2 * √2 * 3.3 * CH * √T) ^ 2 = 8 * 3.3 ^ 2 * CH ^ 2 * T := by
    have e' : (2 * √2 * 3.3 * CH * √T) ^ 2 = 4 * (√2) ^ 2 * 3.3 ^ 2 * CH ^ 2 * (√T) ^ 2 := by ring
    rw [e', sq_sqrt (by norm_num), sq_sqrt hT]; ring
  rw [e] at h2
  nlinarith

example : (0 : ℝ) ≤ (2 * 0 + 2 * π * 3.2 ^ 2 * 8 * 3.3 ^ 2 * 0 ^ 2) * 0 :=
  step6_assembly (I1 := 0) (I2 := 0) le_rfl (by norm_num) (by norm_num) (by simp)

/-- main.tex l.961, "`≤ 2.4×10¹⁸T_j`": the final coefficient with the paper's printed bounds
`C_B ≤ 1.35×10¹⁰` (l.927), `0 ≤ C_H ≤ 2.04×10⁷` (l.959). Value `≤ 2.3328×10¹⁸`. -/
theorem final_paper {CB CH : ℝ} (hCB : CB ≤ 1.35e10) (hCH0 : 0 ≤ CH) (hCH : CH ≤ 2.04e7) :
    2 * CB + 2 * π * 3.2 ^ 2 * 8 * 3.3 ^ 2 * CH ^ 2 ≤ 2.4e18 := by
  have h2 : CH ^ 2 ≤ (2.04e7) ^ 2 := pow_le_pow_left₀ hCH0 hCH 2
  have h3 : π * CH ^ 2 ≤ 3.1416 * (2.04e7) ^ 2 :=
    mul_le_mul pi_lt_d4.le h2 (sq_nonneg _) (by norm_num)
  nlinarith

example : 2 * 0 + 2 * π * 3.2 ^ 2 * 8 * 3.3 ^ 2 * 0 ^ 2 ≤ (2.4e18 : ℝ) :=
  final_paper (by norm_num) le_rfl (by norm_num)

/-- main.tex l.965, "The referee recomputed ... the final coefficient `≤ 2.330×10¹⁸`": from the
referee values `C_B ≤ 1.3415×10¹⁰`, `0 ≤ C_H ≤ 2.0388×10⁷` (value `≤ 2.32996×10¹⁸`). -/
theorem final_referee {CB CH : ℝ} (hCB : CB ≤ 1.3415e10) (hCH0 : 0 ≤ CH) (hCH : CH ≤ 2.0388e7) :
    2 * CB + 2 * π * 3.2 ^ 2 * 8 * 3.3 ^ 2 * CH ^ 2 ≤ 2.330e18 := by
  have h2 : CH ^ 2 ≤ (2.0388e7) ^ 2 := pow_le_pow_left₀ hCH0 hCH 2
  have h3 : π * CH ^ 2 ≤ 3.1416 * (2.0388e7) ^ 2 :=
    mul_le_mul pi_lt_d4.le h2 (sq_nonneg _) (by norm_num)
  nlinarith

example : 2 * 0 + 2 * π * 3.2 ^ 2 * 8 * 3.3 ^ 2 * 0 ^ 2 ≤ (2.330e18 : ℝ) :=
  final_referee (by norm_num) le_rfl (by norm_num)

/-- Rounding finding for main.tex l.456 and l.965: the printed rounded pair
`C_B = 1.35×10¹⁰`, `C_H = 2.04×10⁷` gives a coefficient above `2.330×10¹⁸`; the referee's
`2.330×10¹⁸` is reproduced only from the tighter values (`final_referee`, `final_exact`). -/
theorem final_from_paper_rounded_gt :
    (2.330e18 : ℝ) < 2 * 1.35e10 + 2 * π * 3.2 ^ 2 * 8 * 3.3 ^ 2 * (2.04e7) ^ 2 := by
  have := pi_gt_d4
  nlinarith

/-- Theorem Q, main.tex l.453 and l.961, the whole numeric chain with the exact constants:
for `0 ≤ K_a ≤ 1361600`, `0 ≤ K_b ≤ 576`, `C_B = 3136πK_a`,
`C_H = (104(9π)^{1/2}C_B^{1/2} + 8(πK_b/2)^{1/2} + 1)/π`, the final coefficient
`2C_B + 2π·3.2²·8·3.3²C_H²` is at most `2.330×10¹⁸ < 2.4×10¹⁸` (exact value at the maxima
`2.32989...×10¹⁸`). -/
theorem final_exact {Ka Kb : ℝ} (ha0 : 0 ≤ Ka) (ha : Ka ≤ 1361600) (hb0 : 0 ≤ Kb) (hb : Kb ≤ 576) :
    let CB := 3136 * π * Ka
    let CH := (104 * √(9 * π) * √CB + 8 * √(π * Kb / 2) + 1) / π
    CB ≤ 1.3415e10 ∧ CH ≤ 2.0388e7 ∧
      2 * CB + 2 * π * 3.2 ^ 2 * 8 * 3.3 ^ 2 * CH ^ 2 ≤ 2.330e18 ∧
      2 * CB + 2 * π * 3.2 ^ 2 * 8 * 3.3 ^ 2 * CH ^ 2 ≤ 2.4e18 := by
  intro CB CH
  have hCB : CB ≤ 1.3415e10 := (CB_bounds ha0 ha).1
  have hCH : CH ≤ 2.0388e7 := CH_exact_le ha0 ha hb0 hb
  have hCH0 : 0 ≤ CH := by positivity
  have hf := final_referee hCB hCH0 hCH
  exact ⟨hCB, hCH, hf, by linarith⟩

example := final_exact (Ka := 1361600) (Kb := 576) (by norm_num) le_rfl (by norm_num) le_rfl

/-- main.tex l.961, "Undoing the rescaling (`d²k = λ_j²d²κ`, `3.2λ_j < π`) gives (Q1)": the
integral over `D_{3.2λ}(c*)` is `λ²` times the rescaled one, so it is at most
`C_Qλ²T` with `C_Q = 2.4×10¹⁸`. -/
theorem rescale {lam I coef T CQ : ℝ} (hT : 0 ≤ T) (hI : I ≤ coef * T) (hc : coef ≤ CQ) :
    lam ^ 2 * I ≤ CQ * lam ^ 2 * T := by
  have h1 : coef * T ≤ CQ * T := mul_le_mul_of_nonneg_right hc hT
  have h2 : lam ^ 2 * I ≤ lam ^ 2 * (CQ * T) :=
    mul_le_mul_of_nonneg_left (hI.trans h1) (sq_nonneg lam)
  linarith

example : (1 : ℝ) ^ 2 * 0 ≤ 2.4e18 * 1 ^ 2 * 0 :=
  rescale (coef := 0) le_rfl (by norm_num) (by norm_num)

/-!
## Numeric claims of the proof not turned into a statement here

* l.879 (Q11) `‖[u] − [v]‖ ≤ √2|u − v|/|v|`: projector geometry, used as a hypothesis shape in
  `QD_offB` and `step6_proj`; not proved here.
* l.930 "`|h_j| ≥ 1/2` on `D̄_{5.5}`" and l.961 "`|ℓ| ≥ 1/2` on `D_{3.2}`": limits
  (`|â + κ̄b̂| ≥ 1`), no arithmetic beyond `1 > 1/2`.
* l.930 `‖P − P'‖² ≤ 2` for rank one projectors (used in `QD_onB`): on paper.
* l.946 (ii) Cauchy Schwarz with `|η| ≤ 1`: analytic, no constant beyond `1`.
* l.957 Step 4, the factor `π` from Stokes and residues
  (`(i/2)∮_{|κ|=5} … dκ̄ = π[H_r(α) − H_r(0)] + πρE_α(κ₀)`): residue calculus, not here.
* l.949 the radii `R₂ ∈ (6,7)`, `R₁ ∈ (3.5,4)` and `8λ_j < π`: choices; used in
  `QD_tA`, `QD_S`, `QD_mean_value_radius`, `QE_tB`.
* l.959 the "large `j`" conditions `1 + 3.2K_ζλ² ≤ 2`, `7.1 + 21K_ζλ ≤ 8` and
  `π|ρ|·3.2K_ζλ ≤ c_N^{1/2}`: hypotheses of `step5`, `step5_Eterm` (true as `λ_j → 0`;
  `K_ζ` is finite but not computed in the paper).
* l.933 `|∂_κη| ≤ 1` for the cut off `η` (rising on the annulus of width 1): taken as given; it
  enters `step5` through `Y ≤ sup_A|G_α|·∫_A|V^b − H|`.
* l.961 `|κ₀| ≤ 0.1` (from `κ₀ → 0`): a "large `j`" hypothesis of `step6_eps`.
* l.963 Step 7 (`s → 1`, `κ_L → 0` give (Q2)): limits only.
* The existence of a cut off `θ` with `sup θ' ≤ 2/(τ₂ − τ₁)` (l.890) is taken as given.
-/

#print axioms K_a_le
#print axioms K_b_le
#print axioms V_bound
#print axioms QB_first
#print axioms QB_pointwise_second
#print axioms QB_K
#print axioms QB_chi
#print axioms QC_kernel
#print axioms QD_tA
#print axioms QD_S
#print axioms QD_offB
#print axioms CB_bounds
#print axioms QZ_segment
#print axioms QZ_far
#print axioms QZ_far_sharp
#print axioms QZ_supA
#print axioms QZ_radial
#print axioms QZ_L2_rational
#print axioms QZ_E_L2
#print axioms QZ_L2
#print axioms QE_tB
#print axioms thmQ_energy
#print axioms lip52_reconstruction
#print axioms step3
#print axioms step5_Eterm
#print axioms step5
#print axioms CH_exact_le
#print axioms CH_from_rounded_CB_gt
#print axioms step6_assembly
#print axioms final_paper
#print axioms final_referee
#print axioms final_from_paper_rounded_gt
#print axioms final_exact
#print axioms rescale
#print axioms CH_from_referee_CB_gt
#print axioms Kfun_mono
#print axioms K_values
#print axioms QB_pointwise_first
#print axioms QB_identity
#print axioms trg_split
#print axioms QC_radial
#print axioms QD_mean_value_radius
#print axioms QD_onB
#print axioms QD_CB
#print axioms CB_exact_lower
#print axioms QZ_poles_in_D4
#print axioms QZ_E_domain
#print axioms QZ_rational
#print axioms QZ_supA_rational
#print axioms QZ_supA_sharp
#print axioms QZ_sqrt16pi
#print axioms QE_numbers
#print axioms lip52_value
#print axioms step3_numbers
#print axioms step6_eps
#print axioms step6_proj
#print axioms vartheta_a
#print axioms vartheta_b
#print axioms mul3_le

end Qgeo.QConstants
