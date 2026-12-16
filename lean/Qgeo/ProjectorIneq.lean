import Mathlib
import Qgeo.FprimeConst

/-!
# Projector inequalities for Theorem F′: (Q11) and Step 2

Source: `qgeo/paper/main.tex`, Appendix `app:Fprime` (lines 852 to 873), Step 2 of the proof of
Theorem F′ (line 867), and the projector inequality (Q11) of Appendix `app:Q` (lines 877 to 880).

`FprimeConst.lean` took the two Step 2 inequalities `2δ² ≤ ‖P − L‖²`, `|t − t_L| ≤ ‖P − L‖`
as hypotheses. Here they are proved, and fed into `FprimeConst.good_point` and
`FprimeConst.lemma_Q1`.

Model of the Hilbert Schmidt norm. Everything is in a complex inner product space `E` (no
dimension assumption). `[v]` is `proj v x = (⟨v,x⟩/‖v‖²) v` (`proj_spec`: it fixes `v` and its
residual is orthogonal to `v`). For nonzero `u, v` the operator `[u] − [v]` has rank at most two,
and we define its squared Hilbert Schmidt norm by the closed form
`hsSq u v = 2 − 2|⟨u,v⟩|²/(‖u‖²‖v‖²)`, `hs = √hsSq`. `hsSq_eq_sum` proves that this is
`∑ᵢ ‖([u] − [v]) bᵢ‖²` for every orthonormal basis `(bᵢ)` when `E` has one (finite dimension,
e.g. `ℂ^N` as in the paper). Likewise `t_L = tr(L|b̂⟩⟨b̂|)` is `tL ℓ b = Re⟨b, [ℓ] b⟩`, and
`tL_eq_trace` proves it equals `∑ᵢ ⟨bᵢ, [ℓ](|b⟩⟨b| bᵢ)⟩`.

Contents.
* (Q11) `Q11`: `‖[u] − [v]‖ ≤ √2 |u − v|/|v|`; sharp (`Q11_sharp`, `Q11_sharp_instance`).
* Step 2: `step2_delta` (`2δ² ≤ ‖P − L‖²`, sharp: `step2_delta_sharp`), `step2_t`
  (`|t − t_L| ≤ ‖P − L‖`), and the stronger `step2_t_strong` (`|t − t_L| ≤ ‖P − L‖/√2`,
  sharp: `step2_t_sharp`). The paper's constant 1 in `|t − t_L| ≤ ‖P − L‖` is not sharp; the
  sharp constant is `1/√2`. `step2_t` does not need the range of `L` to lie in `Π`.
* Step 2 good points: `step2_good_point` (the hypotheses of `FprimeConst.good_point` discharged).
* Combination with Lemma Q1: `pointwise_Q1`, with instances `pointwise_Q1_inner_instance`,
  `pointwise_Q1_outer_instance`.
* Line map: `tL_line`, `t_L(k) = |k|²/(s²λ² + |k|²)` for `L(k) = [sλ â + k b̂]`.

Nothing in this file disagrees with the paper. The finding is only that the constant of
`|t − t_L| ≤ ‖P − L‖` can be improved to `1/√2`.
-/

namespace Qgeo.ProjectorIneq

open Real ComplexConjugate

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-! ## Definitions and the model of the Hilbert Schmidt norm -/

/-- The orthogonal projector `[v]` onto `ℂ v`: `[v] x = (⟨v,x⟩/‖v‖²) v` (main.tex l.877). -/
noncomputable def proj (v x : E) : E := (⟪v, x⟫ / ((‖v‖ : ℂ) ^ 2)) • v

/-- `‖[u] − [v]‖²_HS = 2 − 2|⟨u,v⟩|²/(‖u‖²‖v‖²)`, see `hsSq_eq_sum`. -/
noncomputable def hsSq (u v : E) : ℝ := 2 - 2 * (‖⟪u, v⟫‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2))

/-- `‖[u] − [v]‖_HS`. -/
noncomputable def hs (u v : E) : ℝ := √(hsSq u v)

/-- `t_L = tr(L |b̂⟩⟨b̂|) = ⟨b̂, L b̂⟩` for `L = [ℓ]` (main.tex l.867), see `tL_eq_trace`. -/
noncomputable def tL (ℓ e : E) : ℝ := (⟪e, proj ℓ e⟫).re

/-- `⟨v, v⟩ = ‖v‖²` with the coercion `ℝ → ℂ` of `Complex`. -/
lemma inner_self_C (v : E) : ⟪v, v⟫ = ((‖v‖ : ℝ) : ℂ) ^ 2 := by
  apply Complex.ext
  · rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v
  · rw [← Complex.ofReal_pow, Complex.ofReal_im]
    simpa using inner_self_im (𝕜 := ℂ) v

lemma nsq (v : E) : ‖v‖ ^ 2 = (⟪v, v⟫).re := by
  rw [inner_self_C, ← Complex.ofReal_pow, Complex.ofReal_re]

lemma csq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- `[v]` is the orthogonal projector onto `ℂ v`: `[v] v = v` and `x − [v]x ⊥ v`. -/
theorem proj_spec (v x : E) (hv : v ≠ 0) : ⟪v, x - proj v x⟫ = 0 ∧ proj v v = v := by
  have hn : ((‖v‖ : ℂ) ^ 2) ≠ 0 := by
    have : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hv)
    exact pow_ne_zero 2 this
  have hvv : ⟪v, v⟫ = (‖v‖ : ℂ) ^ 2 := inner_self_C v
  constructor
  · unfold proj
    rw [inner_sub_right, inner_smul_right, hvv, div_mul_cancel₀ _ hn, sub_self]
  · unfold proj
    rw [hvv, div_self hn, one_smul]

theorem hsSq_nonneg (u v : E) : 0 ≤ hsSq u v := by
  unfold hsSq
  have h := norm_inner_le_norm (𝕜 := ℂ) u v
  have h2 : ‖⟪u, v⟫‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : ‖⟪u, v⟫‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
  linarith

theorem hs_nonneg (u v : E) : 0 ≤ hs u v := Real.sqrt_nonneg _

/-- Justification of the model (finite dimension): for any orthonormal basis `(bᵢ)`,
`∑ᵢ ‖([u] − [v]) bᵢ‖² = hsSq u v`, i.e. `hsSq` is the squared Hilbert Schmidt norm. -/
theorem hsSq_eq_sum {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℂ E) (u v : E)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ∑ i, ‖proj u (B i) - proj v (B i)‖ ^ 2 = hsSq u v := by
  have hu' : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu
  have hv' : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  have huu : ⟪u, u⟫ = (‖u‖ : ℂ) ^ 2 := inner_self_C u
  have hvv : ⟪v, v⟫ = (‖v‖ : ℂ) ^ 2 := inner_self_C v
  have key : ∀ e : E, ((‖proj u e - proj v e‖ ^ 2 : ℝ) : ℂ) =
      (⟪u, e⟫ * ⟪e, u⟫) / (‖u‖ : ℂ) ^ 2
      - (⟪v, e⟫ * ⟪e, u⟫) * ⟪u, v⟫ / ((‖u‖ : ℂ) ^ 2 * (‖v‖ : ℂ) ^ 2)
      - (⟪u, e⟫ * ⟪e, v⟫) * ⟪v, u⟫ / ((‖u‖ : ℂ) ^ 2 * (‖v‖ : ℂ) ^ 2)
      + (⟪v, e⟫ * ⟪e, v⟫) / (‖v‖ : ℂ) ^ 2 := by
    intro e
    have hw := inner_self_C (proj u e - proj v e)
    rw [Complex.ofReal_pow, ← hw]
    unfold proj
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, huu, hvv,
      map_div₀, map_pow, Complex.conj_ofReal, inner_conj_symm]
    field_simp
    ring
  have hz : ((‖⟪u, v⟫‖ : ℝ) : ℂ) ^ 2 = ⟪u, v⟫ * ⟪v, u⟫ := by
    rw [← inner_conj_symm v u, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsum : ((∑ i, ‖proj u (B i) - proj v (B i)‖ ^ 2 : ℝ) : ℂ) = ((hsSq u v : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [key]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_mul, OrthonormalBasis.sum_inner_mul_inner]
    unfold hsSq
    push_cast
    rw [hz, huu, hvv]
    field_simp
    ring
  exact_mod_cast hsum

lemma inner_proj_self (ℓ e : E) :
    ⟪e, proj ℓ e⟫ = ((‖⟪ℓ, e⟫‖ ^ 2 / ‖ℓ‖ ^ 2 : ℝ) : ℂ) := by
  unfold proj
  rw [inner_smul_right, ← inner_conj_symm e ℓ, div_mul_eq_mul_div, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- `t_L = ⟨b, [ℓ] b⟩ = |⟨ℓ,b⟩|²/‖ℓ‖²`. -/
theorem tL_eq (ℓ e : E) : tL ℓ e = ‖⟪ℓ, e⟫‖ ^ 2 / ‖ℓ‖ ^ 2 := by
  unfold tL; rw [inner_proj_self, Complex.ofReal_re]

/-- Justification of `t_L = tr(L |b̂⟩⟨b̂|)` (finite dimension): the trace
`∑ᵢ ⟨bᵢ, [ℓ](|e⟩⟨e| bᵢ)⟩` over any orthonormal basis equals `tL ℓ e`. -/
theorem tL_eq_trace {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℂ E) (ℓ e : E) :
    ∑ i, ⟪B i, proj ℓ (⟪e, B i⟫ • e)⟫ = (tL ℓ e : ℂ) := by
  have hlin : ∀ c : ℂ, proj ℓ (c • e) = c • proj ℓ e := by
    intro c; unfold proj; rw [inner_smul_right, smul_smul, mul_div_assoc]
  simp only [hlin, inner_smul_right]
  rw [B.sum_inner_mul_inner, inner_proj_self, tL_eq]

/-! ## (Q11) -/

/-- Squared form of (Q11): `‖[u] − [v]‖² ≤ 2|u − v|²/|v|²`. -/
theorem hsSq_le (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) :
    hsSq u v ≤ 2 * (‖u - v‖ ^ 2 / ‖v‖ ^ 2) := by
  have hA : 0 < ‖u‖ ^ 2 := by have := norm_pos_iff.mpr hu; positivity
  have hB : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv; positivity
  have hAB : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_pos hA hB
  have hsub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪u, v⟫).re + ‖v‖ ^ 2 := by
    rw [nsq (u - v), nsq u, nsq v, inner_sub_left, inner_sub_right, inner_sub_right,
      ← inner_conj_symm v u]
    simp only [Complex.sub_re, Complex.conj_re]; ring
  have key : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖u - v‖ ^ 2 := by
    rw [hsub, csq ⟪u, v⟫]
    nlinarith [sq_nonneg (‖u‖ ^ 2 - (⟪u, v⟫).re), sq_nonneg (⟪u, v⟫).im]
  have e1 : 1 - ‖u - v‖ ^ 2 / ‖v‖ ^ 2 =
      (‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖u‖ ^ 2 * ‖u - v‖ ^ 2) / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    rw [sub_div, div_self hAB.ne', mul_div_mul_left _ _ hA.ne']
  have e2 : 1 - ‖u - v‖ ^ 2 / ‖v‖ ^ 2 ≤ ‖⟪u, v⟫‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    rw [e1]; exact div_le_div_of_nonneg_right (by linarith) hAB.le
  unfold hsSq; linarith

/-- **(Q11)** (main.tex l.878 to l.880): for nonzero `u, v`,
`‖[u] − [v]‖_HS ≤ √2 |u − v|/|v|`. -/
theorem Q11 (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) : hs u v ≤ √2 * ‖u - v‖ / ‖v‖ := by
  have h := hsSq_le u v hu hv
  have e : 2 * (‖u - v‖ ^ 2 / ‖v‖ ^ 2) = (√2 * ‖u - v‖ / ‖v‖) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [e] at h
  unfold hs
  calc √(hsSq u v) ≤ √((√2 * ‖u - v‖ / ‖v‖) ^ 2) := Real.sqrt_le_sqrt h
    _ = √2 * ‖u - v‖ / ‖v‖ := Real.sqrt_sq (by positivity)

/-- (Q11) is sharp: for orthonormal `a, b`, `u = a`, `v = a + b` give equality (both sides 1). -/
theorem Q11_sharp (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    a ≠ 0 ∧ a + b ≠ 0 ∧ hs a (a + b) = 1 ∧ hs a (a + b) = √2 * ‖a - (a + b)‖ / ‖a + b‖ := by
  have haa : ⟪a, a⟫ = 1 := FprimeConst.inner_self_of_norm_one ha
  have hbb : ⟪b, b⟫ = 1 := FprimeConst.inner_self_of_norm_one hb
  have hba : ⟪b, a⟫ = 0 := inner_eq_zero_symm.mp hab
  have hab2 : ‖a + b‖ ^ 2 = 2 := by
    rw [nsq (a + b)]
    simp only [inner_add_left, inner_add_right, haa, hbb, hab, hba]
    norm_num
  have hab1 : ‖a + b‖ = √2 := by rw [← hab2, Real.sqrt_sq (norm_nonneg _)]
  have hmb : ‖a - (a + b)‖ = 1 := by rw [show a - (a + b) = -b by abel, norm_neg, hb]
  have hip : ‖⟪a, a + b⟫‖ = 1 := by rw [inner_add_right, haa, hab, add_zero, norm_one]
  have hs1 : hs a (a + b) = 1 := by
    unfold hs hsSq; rw [hip, ha, hab2]; norm_num
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, hs1, ?_⟩
  · intro h; rw [h, norm_zero] at ha; norm_num at ha
  · intro h; rw [h, norm_zero] at hab1; linarith
  · rw [hs1, hmb, hab1, mul_one, div_self hs2.ne']

/-- Non-vacuity and sharpness of (Q11) in `ℂ²`. -/
theorem Q11_sharp_instance :
    ∃ u v : EuclideanSpace ℂ (Fin 2), u ≠ 0 ∧ v ≠ 0 ∧ hs u v = √2 * ‖u - v‖ / ‖v‖ := by
  have hON := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  obtain ⟨h1, h2, -, h3⟩ := Q11_sharp (EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (EuclideanSpace.basisFun (Fin 2) ℂ 1) (hON.1 0) (hON.1 1)
    (hON.2 (show (0 : Fin 2) ≠ 1 by decide))
  exact ⟨_, _, h1, h2, h3⟩

/-! ## Step 2, first inequality: `2δ² ≤ ‖P − L‖²` -/

lemma step2_delta_core (ψ a b ℓ η : E) (la lb : ℂ) (hψ : ‖ψ‖ = 1)
    (hℓ : ℓ = la • a + lb • b) (hℓ0 : ℓ ≠ 0) (hηa : ⟪a, η⟫ = 0) (hηb : ⟪b, η⟫ = 0)
    (hp : ψ - η = ⟪a, ψ⟫ • a + ⟪b, ψ⟫ • b) :
    2 * ‖η‖ ^ 2 ≤ hsSq ψ ℓ := by
  have hℓη : ⟪ℓ, η⟫ = 0 := by
    rw [hℓ, inner_add_left, inner_smul_left, inner_smul_left, hηa, hηb]; simp
  have hηℓ : ⟪η, ℓ⟫ = 0 := by rw [← inner_conj_symm, hℓη, map_zero]
  have hpη : ⟪ψ - η, η⟫ = 0 := by
    rw [hp, inner_add_left, inner_smul_left, inner_smul_left, hηa, hηb]; simp
  have hpy : ‖ψ - η‖ ^ 2 = 1 - ‖η‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (ψ - η) η hpη
    rw [sub_add_cancel, hψ] at h
    nlinarith [h]
  have hcs : ‖⟪ψ, ℓ⟫‖ ≤ ‖ψ - η‖ * ‖ℓ‖ := by
    have e : ⟪ψ, ℓ⟫ = ⟪ψ - η, ℓ⟫ := by rw [inner_sub_left, hηℓ, sub_zero]
    rw [e]; exact norm_inner_le_norm _ _
  have hℓpos : 0 < ‖ℓ‖ := norm_pos_iff.mpr hℓ0
  have hcs2 : ‖⟪ψ, ℓ⟫‖ ^ 2 ≤ (1 - ‖η‖ ^ 2) * ‖ℓ‖ ^ 2 := by
    rw [← hpy, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hdiv : ‖⟪ψ, ℓ⟫‖ ^ 2 / (‖ψ‖ ^ 2 * ‖ℓ‖ ^ 2) ≤ 1 - ‖η‖ ^ 2 := by
    rw [hψ, one_pow, one_mul, div_le_iff₀ (by positivity)]; exact hcs2
  unfold hsSq; linarith

/-- **Step 2, `2δ² ≤ ‖P − L‖²`** (main.tex l.867). `P = [ψ]`, `ψ` a unit vector; `L = [ℓ]` a
rank one orthogonal projector with range in `Π = span(â, b̂)` (`ℓ = l_a â + l_b b̂ ≠ 0`);
`δ = |(1 − p_Π)ψ|` (`FprimeConst.outOfPlane`). -/
theorem step2_delta (ψ a b ℓ : E) (la lb : ℂ) (hψ : ‖ψ‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) (hℓ : ℓ = la • a + lb • b) (hℓ0 : ℓ ≠ 0) :
    2 * ‖FprimeConst.outOfPlane a b ψ‖ ^ 2 ≤ hsSq ψ ℓ := by
  obtain ⟨hηa, hηb⟩ := FprimeConst.outOfPlane_orth a b ψ ha hb hab
  refine step2_delta_core ψ a b ℓ _ la lb hψ hℓ hℓ0 hηa hηb ?_
  unfold FprimeConst.outOfPlane
  rw [sub_sub_cancel]

/-- `2δ² ≤ ‖P − L‖²` is sharp: `â, b̂, ĉ` orthonormal, `ψ = (3/5)â + (4/5)ĉ`, `L = [â]`:
`2δ² = ‖P − L‖² = 32/25`. -/
theorem step2_delta_sharp (a b c : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0) :
    ‖((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c‖ = 1 ∧ a = (1 : ℂ) • a + (0 : ℂ) • b ∧
      a ≠ 0 ∧
      2 * ‖FprimeConst.outOfPlane a b (((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c)‖ ^ 2 =
        hsSq (((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c) a ∧
      hsSq (((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c) a = 32 / 25 := by
  have haa : ⟪a, a⟫ = 1 := FprimeConst.inner_self_of_norm_one ha
  have hcc : ⟪c, c⟫ = 1 := FprimeConst.inner_self_of_norm_one hc
  have hba : ⟪b, a⟫ = 0 := inner_eq_zero_symm.mp hab
  have hca : ⟪c, a⟫ = 0 := inner_eq_zero_symm.mp hac
  have haψ : ⟪a, ((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c⟫ = ((3 / 5 : ℝ) : ℂ) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, haa, hac]; ring
  have hbψ : ⟪b, ((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c⟫ = 0 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hba, hbc]; ring
  have hψa : ⟪((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c, a⟫ = ((3 / 5 : ℝ) : ℂ) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, haa, hca, Complex.conj_ofReal,
      Complex.conj_ofReal]; ring
  have hψ2 : ‖((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c‖ ^ 2 = 1 := by
    rw [nsq (((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c)]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, haa, hcc,
      hac, hca, Complex.conj_ofReal]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.mul_im]
    norm_num
  have hψ1 : ‖((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hψ2, Real.sqrt_one]
  have hη : FprimeConst.outOfPlane a b (((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c) =
      ((4 / 5 : ℝ) : ℂ) • c := by
    unfold FprimeConst.outOfPlane
    rw [haψ, hbψ, zero_smul, add_zero]
    abel
  have hη2 : ‖((4 / 5 : ℝ) : ℂ) • c‖ ^ 2 = 16 / 25 := by
    rw [nsq (((4 / 5 : ℝ) : ℂ) • c), inner_smul_left, inner_smul_right, hcc, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.mul_im]
    norm_num
  have hsS : hsSq (((3 / 5 : ℝ) : ℂ) • a + ((4 / 5 : ℝ) : ℂ) • c) a = 32 / 25 := by
    unfold hsSq
    rw [hψa, hψ1, ha, csq ((3 / 5 : ℝ) : ℂ)]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  refine ⟨hψ1, by simp, ?_, ?_, hsS⟩
  · intro h; rw [h, norm_zero] at ha; norm_num at ha
  · rw [hη, hη2, hsS]; norm_num

/-- Non-vacuity and sharpness of `step2_delta` in `ℂ³` (all hypotheses of `step2_delta` hold
with `ψ = (3/5)e₀ + (4/5)e₂`, `â = e₀`, `b̂ = e₁`, `ℓ = e₀`, and equality holds). -/
theorem step2_delta_sharp_instance :
    ∃ (ψ a b ℓ : EuclideanSpace ℂ (Fin 3)) (la lb : ℂ), ‖ψ‖ = 1 ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      ⟪a, b⟫ = 0 ∧ ℓ = la • a + lb • b ∧ ℓ ≠ 0 ∧
      2 * ‖FprimeConst.outOfPlane a b ψ‖ ^ 2 = hsSq ψ ℓ ∧ hsSq ψ ℓ = 32 / 25 := by
  have hON := (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal
  have hab := hON.2 (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨h1, h2, h3, h4, h5⟩ := step2_delta_sharp (EuclideanSpace.basisFun (Fin 3) ℂ 0)
    (EuclideanSpace.basisFun (Fin 3) ℂ 1) (EuclideanSpace.basisFun (Fin 3) ℂ 2)
    (hON.1 0) (hON.1 1) (hON.1 2) hab
    (hON.2 (show (0 : Fin 3) ≠ 2 by decide)) (hON.2 (show (1 : Fin 3) ≠ 2 by decide))
  exact ⟨_, _, _, _, 1, 0, h1, hON.1 0, hON.1 1, hab, h2, h3, h4, h5⟩

/-! ## Step 2, second inequality: `|t − t_L| ≤ ‖P − L‖` -/

/-- Real core of the `t` bound (all quantities in coordinates: `p = ⟨x,e⟩`, `q = ⟨y,e⟩`,
`c = ⟨x,y⟩`, `Y = ‖y‖²`; `nz = ‖y − c x‖²`, `ng = ‖e − p x‖²`, `nw = ‖Y p x − q y‖²`,
`ew = Re⟨e, Y p x − q y⟩`). -/
lemma tdiff_real (p1 p2 q1 q2 c1 c2 Y nz ng nw ew : ℝ) (hY : 0 ≤ Y)
    (hnz : nz = Y - (c1 ^ 2 + c2 ^ 2)) (hng : ng = 1 - (p1 ^ 2 + p2 ^ 2))
    (hcs1 : (q1 - (c1 * p1 + c2 * p2)) ^ 2 + (q2 - (c1 * p2 - c2 * p1)) ^ 2 ≤ nz * ng)
    (hnw : nw = Y * Y * (p1 ^ 2 + p2 ^ 2)
      - 2 * Y * ((p1 * q1 + p2 * q2) * c1 - (p1 * q2 - p2 * q1) * c2) + Y * (q1 ^ 2 + q2 ^ 2))
    (hew : ew = Y * (p1 ^ 2 + p2 ^ 2) - (q1 ^ 2 + q2 ^ 2)) (hcs2 : ew ^ 2 ≤ nw) :
    (Y * (p1 ^ 2 + p2 ^ 2) - (q1 ^ 2 + q2 ^ 2)) ^ 2 ≤ Y * (Y - (c1 ^ 2 + c2 ^ 2)) := by
  subst hnz hng hnw hew
  nlinarith [mul_le_mul_of_nonneg_left hcs1 hY]

/-- For unit `x, e` and any `y`:
`(‖y‖²|⟨x,e⟩|² − |⟨y,e⟩|²)² ≤ ‖y‖²(‖y‖² − |⟨x,y⟩|²)`. Proof: Cauchy Schwarz twice, for
`⟨y − ⟨x,y⟩x, e − ⟨x,e⟩x⟩` and for `⟨e, ‖y‖²⟨x,e⟩x − ⟨y,e⟩y⟩`. -/
theorem tdiff_core (x y e : E) (hx : ‖x‖ = 1) (he : ‖e‖ = 1) :
    (‖y‖ ^ 2 * ‖⟪x, e⟫‖ ^ 2 - ‖⟪y, e⟫‖ ^ 2) ^ 2 ≤ ‖y‖ ^ 2 * (‖y‖ ^ 2 - ‖⟪x, y⟫‖ ^ 2) := by
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, ‖y‖ ^ 2 = Y := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [← hYd]; positivity
  have hxx : ⟪x, x⟫ = 1 := FprimeConst.inner_self_of_norm_one hx
  have hee : ⟪e, e⟫ = 1 := FprimeConst.inner_self_of_norm_one he
  have hyy : ⟪y, y⟫ = (Y : ℂ) := by rw [inner_self_C, ← hYd, Complex.ofReal_pow]
  have hyx : ⟪y, x⟫ = conj ⟪x, y⟫ := (inner_conj_symm y x).symm
  have hex : ⟪e, x⟫ = conj ⟪x, e⟫ := (inner_conj_symm e x).symm
  have hey : ⟪e, y⟫ = conj ⟪y, e⟫ := (inner_conj_symm e y).symm
  have hnz : ‖y - ⟪x, y⟫ • x‖ ^ 2 = Y - ((⟪x, y⟫).re ^ 2 + (⟪x, y⟫).im ^ 2) := by
    rw [nsq (y - ⟪x, y⟫ • x)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hxx, hyy, hyx]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  have hng : ‖e - ⟪x, e⟫ • x‖ ^ 2 = 1 - ((⟪x, e⟫).re ^ 2 + (⟪x, e⟫).im ^ 2) := by
    rw [nsq (e - ⟪x, e⟫ • x)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hxx, hee, hex]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  have hzg : ‖⟪y - ⟪x, y⟫ • x, e - ⟪x, e⟫ • x⟫‖ ^ 2 =
      ((⟪y, e⟫).re - ((⟪x, y⟫).re * (⟪x, e⟫).re + (⟪x, y⟫).im * (⟪x, e⟫).im)) ^ 2 +
      ((⟪y, e⟫).im - ((⟪x, y⟫).re * (⟪x, e⟫).im - (⟪x, y⟫).im * (⟪x, e⟫).re)) ^ 2 := by
    rw [csq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hxx, hyx]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  have hnw : ‖((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y‖ ^ 2 =
      Y * Y * ((⟪x, e⟫).re ^ 2 + (⟪x, e⟫).im ^ 2)
      - 2 * Y * (((⟪x, e⟫).re * (⟪y, e⟫).re + (⟪x, e⟫).im * (⟪y, e⟫).im) * (⟪x, y⟫).re
        - ((⟪x, e⟫).re * (⟪y, e⟫).im - (⟪x, e⟫).im * (⟪y, e⟫).re) * (⟪x, y⟫).im)
      + Y * ((⟪y, e⟫).re ^ 2 + (⟪y, e⟫).im ^ 2) := by
    rw [nsq (((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_mul,
      Complex.conj_ofReal, hxx, hyy, hyx]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  have hew : (⟪e, ((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y⟫).re =
      Y * ((⟪x, e⟫).re ^ 2 + (⟪x, e⟫).im ^ 2) - ((⟪y, e⟫).re ^ 2 + (⟪y, e⟫).im ^ 2) := by
    simp only [inner_sub_right, inner_smul_right, hex, hey]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  have cs1 : ‖⟪y - ⟪x, y⟫ • x, e - ⟪x, e⟫ • x⟫‖ ^ 2 ≤
      ‖y - ⟪x, y⟫ • x‖ ^ 2 * ‖e - ⟪x, e⟫ • x‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  rw [hzg] at cs1
  have cs2 : (⟪e, ((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y⟫).re ^ 2 ≤
      ‖((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y‖ ^ 2 := by
    have h1 : ‖⟪e, ((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y⟫‖ ≤
        ‖((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) e (((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y)
      rwa [he, one_mul] at this
    have h2 : (⟪e, ((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y⟫).re ^ 2 ≤
        ‖⟪e, ((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y⟫‖ ^ 2 := by
      rw [csq]; nlinarith [sq_nonneg (⟪e, ((Y : ℂ) * ⟪x, e⟫) • x - ⟪y, e⟫ • y⟫).im]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have R := tdiff_real (⟪x, e⟫).re (⟪x, e⟫).im (⟪y, e⟫).re (⟪y, e⟫).im (⟪x, y⟫).re (⟪x, y⟫).im
    Y _ _ _ _ hY0 hnz hng cs1 hnw hew cs2
  rw [hYd, csq ⟪x, e⟫, csq ⟪y, e⟫, csq ⟪x, y⟫]
  linarith [R]

/-- `(t − t_L)² ≤ ‖P − L‖²/2` for unit `x` (the state), nonzero `y` (`L = [y]`), unit `e`
(`e = b̂`). -/
theorem tdiff_sq (x y e : E) (hx : ‖x‖ = 1) (hy : y ≠ 0) (he : ‖e‖ = 1) :
    (‖⟪e, x⟫‖ ^ 2 - tL y e) ^ 2 ≤ hsSq x y / 2 := by
  have hY : 0 < ‖y‖ ^ 2 := by have := norm_pos_iff.mpr hy; positivity
  have hne : ‖y‖ ^ 2 ≠ 0 := hY.ne'
  have core := tdiff_core x y e hx he
  rw [tL_eq, norm_inner_symm e x]
  unfold hsSq
  rw [hx, one_pow, one_mul]
  have h1 : ‖y‖ ^ 2 * (‖⟪x, e⟫‖ ^ 2 - ‖⟪y, e⟫‖ ^ 2 / ‖y‖ ^ 2) =
      ‖y‖ ^ 2 * ‖⟪x, e⟫‖ ^ 2 - ‖⟪y, e⟫‖ ^ 2 := by
    rw [mul_sub, mul_div_cancel₀ _ hne]
  have h2 : ‖y‖ ^ 2 * ((2 - 2 * (‖⟪x, y⟫‖ ^ 2 / ‖y‖ ^ 2)) / 2) = ‖y‖ ^ 2 - ‖⟪x, y⟫‖ ^ 2 := by
    have : (2 - 2 * (‖⟪x, y⟫‖ ^ 2 / ‖y‖ ^ 2)) / 2 = 1 - ‖⟪x, y⟫‖ ^ 2 / ‖y‖ ^ 2 := by ring
    rw [this, mul_sub, mul_one, mul_div_cancel₀ _ hne]
  rw [← h1, ← h2] at core
  have hY2 : 0 < (‖y‖ ^ 2) ^ 2 := by positivity
  have h3 : (‖y‖ ^ 2) ^ 2 * (‖⟪x, e⟫‖ ^ 2 - ‖⟪y, e⟫‖ ^ 2 / ‖y‖ ^ 2) ^ 2 ≤
      (‖y‖ ^ 2) ^ 2 * ((2 - 2 * (‖⟪x, y⟫‖ ^ 2 / ‖y‖ ^ 2)) / 2) := by
    calc (‖y‖ ^ 2) ^ 2 * (‖⟪x, e⟫‖ ^ 2 - ‖⟪y, e⟫‖ ^ 2 / ‖y‖ ^ 2) ^ 2
        = (‖y‖ ^ 2 * (‖⟪x, e⟫‖ ^ 2 - ‖⟪y, e⟫‖ ^ 2 / ‖y‖ ^ 2)) ^ 2 := by ring
      _ ≤ ‖y‖ ^ 2 * (‖y‖ ^ 2 * ((2 - 2 * (‖⟪x, y⟫‖ ^ 2 / ‖y‖ ^ 2)) / 2)) := core
      _ = (‖y‖ ^ 2) ^ 2 * ((2 - 2 * (‖⟪x, y⟫‖ ^ 2 / ‖y‖ ^ 2)) / 2) := by ring
  exact le_of_mul_le_mul_left h3 hY2

/-- **Step 2, strong form**: `|t − t_L| ≤ ‖P − L‖_HS/√2`, with `t = |⟨b̂,ψ⟩|²`,
`t_L = tr(L|b̂⟩⟨b̂|)`, `P = [ψ]`, `L = [ℓ]`. No condition on the range of `L`. -/
theorem step2_t_strong (ψ ℓ b : E) (hψ : ‖ψ‖ = 1) (hℓ0 : ℓ ≠ 0) (hb : ‖b‖ = 1) :
    |‖⟪b, ψ⟫‖ ^ 2 - tL ℓ b| ≤ hs ψ ℓ / √2 := by
  unfold hs
  have h := Real.abs_le_sqrt (tdiff_sq ψ ℓ b hψ hℓ0 hb)
  rwa [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)] at h

/-- **Step 2, `|t − t_L| ≤ ‖P − L‖`** (main.tex l.867), as stated in the paper. -/
theorem step2_t (ψ ℓ b : E) (hψ : ‖ψ‖ = 1) (hℓ0 : ℓ ≠ 0) (hb : ‖b‖ = 1) :
    |‖⟪b, ψ⟫‖ ^ 2 - tL ℓ b| ≤ hs ψ ℓ := by
  have h1 : (1 : ℝ) ≤ √2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    rwa [Real.sqrt_one] at this
  exact (step2_t_strong ψ ℓ b hψ hℓ0 hb).trans (div_le_self (hs_nonneg ψ ℓ) h1)

/-- The constant `1/√2` of `step2_t_strong` is attained (so the paper's constant 1 is not
sharp): `ψ = b̂`, `L = [â]`: `|t − t_L| = 1`, `‖P − L‖ = √2`. -/
theorem step2_t_sharp (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    a ≠ 0 ∧ |‖⟪b, b⟫‖ ^ 2 - tL a b| = 1 ∧ hsSq b a = 2 ∧
      2 * (‖⟪b, b⟫‖ ^ 2 - tL a b) ^ 2 = hsSq b a := by
  have hbb : ⟪b, b⟫ = 1 := FprimeConst.inner_self_of_norm_one hb
  have hba : ⟪b, a⟫ = 0 := inner_eq_zero_symm.mp hab
  have htL : tL a b = 0 := by rw [tL_eq, hab, norm_zero]; norm_num
  have hS : hsSq b a = 2 := by unfold hsSq; rw [hba, norm_zero]; norm_num
  refine ⟨?_, ?_, hS, ?_⟩
  · intro h; rw [h, norm_zero] at ha; norm_num at ha
  · rw [hbb, htL, norm_one]; norm_num
  · rw [hbb, htL, norm_one, hS]; norm_num

/-- Non-vacuity of `step2_t` and sharpness of `step2_t_strong` in `ℂ²`. -/
theorem step2_t_sharp_instance :
    ∃ (ψ ℓ b : EuclideanSpace ℂ (Fin 2)), ‖ψ‖ = 1 ∧ ℓ ≠ 0 ∧ ‖b‖ = 1 ∧
      |‖⟪b, ψ⟫‖ ^ 2 - tL ℓ b| = hs ψ ℓ / √2 := by
  have hON := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  obtain ⟨h1, h2, h3, -⟩ := step2_t_sharp (EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (EuclideanSpace.basisFun (Fin 2) ℂ 1) (hON.1 0) (hON.1 1)
    (hON.2 (show (0 : Fin 2) ≠ 1 by decide))
  refine ⟨_, _, _, hON.1 1, h1, hON.1 1, ?_⟩
  rw [h2]
  unfold hs
  rw [h3, div_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

/-! ## Step 2, good points (discharging the hypotheses of `FprimeConst.good_point`) -/

/-- **Step 2, good points** (main.tex l.867): if `‖P − L‖ < 1/16` then `δ² < 1/512`, and with
`t' = t/(1 − δ²)`: `t_L ≤ 4/53 ⇒ t' < 1/4`, `t_L ≥ 1225/1481 ⇒ t' > 3/4`. The two
inequalities of Step 2 that `FprimeConst.good_point` assumed are proved here. -/
theorem step2_good_point (ψ a b ℓ : E) (la lb : ℂ) (hψ : ‖ψ‖ = 1) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (hℓ : ℓ = la • a + lb • b) (hℓ0 : ℓ ≠ 0)
    (hsmall : hs ψ ℓ < 1 / 16) :
    ‖FprimeConst.outOfPlane a b ψ‖ ^ 2 < 1 / 512 ∧
      (tL ℓ b ≤ 4 / 53 →
        ‖⟪b, ψ⟫‖ ^ 2 / (1 - ‖FprimeConst.outOfPlane a b ψ‖ ^ 2) < 1 / 4) ∧
      (1225 / 1481 ≤ tL ℓ b →
        3 / 4 < ‖⟪b, ψ⟫‖ ^ 2 / (1 - ‖FprimeConst.outOfPlane a b ψ‖ ^ 2)) := by
  have hδ : 2 * ‖FprimeConst.outOfPlane a b ψ‖ ^ 2 ≤ hs ψ ℓ ^ 2 := by
    unfold hs
    rw [Real.sq_sqrt (hsSq_nonneg ψ ℓ)]
    exact step2_delta ψ a b ℓ la lb hψ ha hb hab hℓ hℓ0
  exact FprimeConst.good_point (hs ψ ℓ) _ _ (tL ℓ b) (hs_nonneg ψ ℓ) hsmall (sq_nonneg _) hδ
    (step2_t ψ ℓ b hψ hℓ0 hb)

/-! ## Item 4: Step 2 combined with Lemma Q1 -/

/-- **Pointwise statement for Step 3** (main.tex l.857 and l.867). Hypotheses: those of Lemma Q1
on `M` (`M = H(k) − E₁(k)`), `ψ` (`ψ₁(k)`) and the orthonormal pair `(â, b̂)`; a rank one
projector `L = [ℓ]` with range in `Π`; and `‖P − L‖ < 1/16`. Conclusions: `δ² ≤ ‖P − L‖²/2`,
`δ² < 1/512`, Lemma Q1 (ii) where `t_L ≤ 4/53`, Lemma Q1 (i) where `t_L ≥ 1225/1481`, and
(iii). These are the bounds on `v = 2u` that Step 3 averages (`FprimeConst.envelope_lower`,
`FprimeConst.envelope_upper`). -/
theorem pointwise_Q1 (M : E →ₗ[ℂ] E) (hM : M.IsSymmetric) (W D : ℝ)
    (hM0 : ∀ x, 0 ≤ (⟪x, M x⟫).re) (hMW : ∀ x, (⟪x, M x⟫).re ≤ W * ‖x‖ ^ 2)
    (ψ : E) (hψ : ‖ψ‖ = 1) (hMψ : M ψ = 0)
    (hgap : ∀ x, D * (‖x‖ ^ 2 - ‖⟪ψ, x⟫‖ ^ 2) ≤ (⟪x, M x⟫).re)
    (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (ℓ : E) (la lb : ℂ) (hℓ : ℓ = la • a + lb • b) (hℓ0 : ℓ ≠ 0)
    (hsmall : hs ψ ℓ < 1 / 16) :
    ‖FprimeConst.outOfPlane a b ψ‖ ^ 2 ≤ hsSq ψ ℓ / 2 ∧
      ‖FprimeConst.outOfPlane a b ψ‖ ^ 2 < 1 / 512 ∧
      (tL ℓ b ≤ 4 / 53 →
        D / 4 - 10 * W * ‖FprimeConst.outOfPlane a b ψ‖ ^ 2 ≤ FprimeConst.vdiff M a b) ∧
      (1225 / 1481 ≤ tL ℓ b →
        FprimeConst.vdiff M a b ≤ 6 * W * ‖FprimeConst.outOfPlane a b ψ‖ ^ 2) ∧
      |FprimeConst.vdiff M a b| ≤ W := by
  obtain ⟨hδ, hin, hout⟩ := step2_good_point ψ a b ℓ la lb hψ ha hb hab hℓ hℓ0 hsmall
  obtain ⟨hQ12, hQ3⟩ := FprimeConst.lemma_Q1 M hM W D hM0 hMW ψ hψ hMψ hgap a b ha hb hab
  have hhalf : ‖FprimeConst.outOfPlane a b ψ‖ ^ 2 ≤ 1 / 2 := by linarith
  obtain ⟨hQi, hQii⟩ := hQ12 hhalf
  have hd := step2_delta ψ a b ℓ la lb hψ ha hb hab hℓ hℓ0
  exact ⟨by linarith, hδ, fun h => hQii (hin h).le, fun h => hQi (hout h).le, hQ3⟩

/-! ## Instances for `pointwise_Q1` -/

/-- `M = |b⟩⟨b|`, used in the instances. -/
noncomputable def rk1 (b : E) : E →ₗ[ℂ] E where
  toFun x := ⟪b, x⟫ • b
  map_add' x y := by simp only [inner_add_right, add_smul]
  map_smul' c x := by simp only [inner_smul_right, smul_smul, RingHom.id_apply]

lemma rk1_apply (b x : E) : rk1 b x = ⟪b, x⟫ • b := rfl

lemma rk1_symm (b : E) : (rk1 b).IsSymmetric := by
  intro x y
  rw [rk1_apply, rk1_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

lemma rk1_form (b x : E) : (⟪x, rk1 b x⟫).re = ‖⟪b, x⟫‖ ^ 2 := by
  rw [rk1_apply, inner_smul_right, ← inner_conj_symm x b, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma rk1_le (b x : E) (hb : ‖b‖ = 1) : (⟪x, rk1 b x⟫).re ≤ 1 * ‖x‖ ^ 2 := by
  rw [rk1_form, one_mul]
  have h := norm_inner_le_norm (𝕜 := ℂ) b x
  rw [hb, one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma parseval2 (B : OrthonormalBasis (Fin 2) ℂ E) (x : E) :
    ‖x‖ ^ 2 = ‖⟪B 0, x⟫‖ ^ 2 + ‖⟪B 1, x⟫‖ ^ 2 := by
  have h := B.sum_inner_mul_inner x x
  rw [Fin.sum_univ_two, ← inner_conj_symm x (B 0), ← inner_conj_symm x (B 1),
    ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
    inner_self_C] at h
  rw [Complex.sq_norm, Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_pow]
  exact h.symm

lemma hs_self (a : E) (ha : ‖a‖ = 1) : hs a a = 0 := by
  unfold hs hsSq
  rw [FprimeConst.inner_self_of_norm_one ha, norm_one, ha]
  norm_num

/-- Non-vacuity of `pointwise_Q1`, inner case: any orthonormal basis `(e₀, e₁)` of a two
dimensional space, `M = |e₁⟩⟨e₁|`, `W = D = 1`, `ψ = ℓ = â = e₀`, `b̂ = e₁`. All hypotheses
hold, `t_L = 0 ≤ 4/53`, and the conclusion (ii) follows. -/
theorem pointwise_Q1_inner_instance (B : OrthonormalBasis (Fin 2) ℂ E) :
    tL (B 0) (B 1) ≤ 4 / 53 ∧
      1 / 4 - 10 * 1 * ‖FprimeConst.outOfPlane (B 0) (B 1) (B 0)‖ ^ 2 ≤
        FprimeConst.vdiff (rk1 (B 1)) (B 0) (B 1) := by
  have hON := B.orthonormal
  have ha : ‖B 0‖ = 1 := hON.1 0
  have hb : ‖B 1‖ = 1 := hON.1 1
  have hab : ⟪B 0, B 1⟫ = 0 := hON.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hba : ⟪B 1, B 0⟫ = 0 := hON.2 (show (1 : Fin 2) ≠ 0 by decide)
  have htL : tL (B 0) (B 1) ≤ 4 / 53 := by rw [tL_eq, hab, norm_zero]; norm_num
  have hne : B 0 ≠ 0 := by intro h; rw [h, norm_zero] at ha; norm_num at ha
  have P := pointwise_Q1 (rk1 (B 1)) (rk1_symm _) 1 1
    (fun x => by rw [rk1_form]; positivity) (fun x => rk1_le (B 1) x hb)
    (B 0) ha (by rw [rk1_apply, hba, zero_smul])
    (fun x => by rw [rk1_form, one_mul, parseval2 B x]; linarith)
    (B 0) (B 1) ha hb hab (B 0) 1 0 (by simp) hne (by rw [hs_self _ ha]; norm_num)
  exact ⟨htL, P.2.2.1 htL⟩

/-- Non-vacuity of `pointwise_Q1`, outer case: `M = |e₀⟩⟨e₀|`, `ψ = ℓ = b̂ = e₁`, `â = e₀`;
`t_L = 1 ≥ 1225/1481`, and the conclusion (i) follows. -/
theorem pointwise_Q1_outer_instance (B : OrthonormalBasis (Fin 2) ℂ E) :
    1225 / 1481 ≤ tL (B 1) (B 1) ∧
      FprimeConst.vdiff (rk1 (B 0)) (B 0) (B 1) ≤
        6 * 1 * ‖FprimeConst.outOfPlane (B 0) (B 1) (B 1)‖ ^ 2 := by
  have hON := B.orthonormal
  have ha : ‖B 0‖ = 1 := hON.1 0
  have hb : ‖B 1‖ = 1 := hON.1 1
  have hab : ⟪B 0, B 1⟫ = 0 := hON.2 (show (0 : Fin 2) ≠ 1 by decide)
  have htL : 1225 / 1481 ≤ tL (B 1) (B 1) := by
    rw [tL_eq, FprimeConst.inner_self_of_norm_one hb, norm_one, hb]; norm_num
  have hne : B 1 ≠ 0 := by intro h; rw [h, norm_zero] at hb; norm_num at hb
  have P := pointwise_Q1 (rk1 (B 0)) (rk1_symm _) 1 1
    (fun x => by rw [rk1_form]; positivity) (fun x => rk1_le (B 0) x ha)
    (B 1) hb (by rw [rk1_apply, hab, zero_smul])
    (fun x => by rw [rk1_form, one_mul, parseval2 B x]; linarith)
    (B 0) (B 1) ha hb hab (B 1) 0 1 (by simp) hne (by rw [hs_self _ hb]; norm_num)
  exact ⟨htL, P.2.2.2.1 htL⟩

/-- The instances in `ℂ²`. -/
theorem pointwise_Q1_instance_C2 :
    tL (EuclideanSpace.basisFun (Fin 2) ℂ 0) (EuclideanSpace.basisFun (Fin 2) ℂ 1) ≤ 4 / 53 ∧
      1225 / 1481 ≤
        tL (EuclideanSpace.basisFun (Fin 2) ℂ 1) (EuclideanSpace.basisFun (Fin 2) ℂ 1) :=
  ⟨(pointwise_Q1_inner_instance (EuclideanSpace.basisFun (Fin 2) ℂ)).1,
    (pointwise_Q1_outer_instance (EuclideanSpace.basisFun (Fin 2) ℂ)).1⟩

/-! ## The line map -/

/-- **Line map** (main.tex l.867): for `L(k) = [sλ â + k b̂]`,
`t_L(k) = |k|²/(s²λ² + |k|²)`. -/
theorem tL_line (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (s l : ℝ) (k : ℂ) :
    tL (((s * l : ℝ) : ℂ) • a + k • b) b = ‖k‖ ^ 2 / (s ^ 2 * l ^ 2 + ‖k‖ ^ 2) := by
  have haa : ⟪a, a⟫ = 1 := FprimeConst.inner_self_of_norm_one ha
  have hbb : ⟪b, b⟫ = 1 := FprimeConst.inner_self_of_norm_one hb
  have hba : ⟪b, a⟫ = 0 := inner_eq_zero_symm.mp hab
  have h1 : ⟪b, ((s * l : ℝ) : ℂ) • a + k • b⟫ = k := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hba, hbb]; ring
  have h2 : ‖((s * l : ℝ) : ℂ) • a + k • b‖ ^ 2 = s ^ 2 * l ^ 2 + ‖k‖ ^ 2 := by
    rw [nsq (((s * l : ℝ) : ℂ) • a + k • b), csq k]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, haa, hbb,
      hab, hba, Complex.conj_ofReal]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im]
    ring
  rw [tL_eq, norm_inner_symm (((s * l : ℝ) : ℂ) • a + k • b) b, h1, h2]

/-- The line map is a projector with range in `Π` (so `step2_delta` applies to it) whenever
`(sλ, k) ≠ 0`; in particular for `s, λ > 0`. -/
theorem line_ne_zero (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (s l : ℝ)
    (hs : 0 < s) (hl : 0 < l) (k : ℂ) : ((s * l : ℝ) : ℂ) • a + k • b ≠ 0 := by
  intro h
  have haa : ⟪a, a⟫ = 1 := FprimeConst.inner_self_of_norm_one ha
  have h1 : ⟪a, ((s * l : ℝ) : ℂ) • a + k • b⟫ = ((s * l : ℝ) : ℂ) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, haa, hab]; ring
  rw [h, inner_zero_right] at h1
  have h2 : (s * l : ℝ) = 0 := by exact_mod_cast h1.symm
  have : 0 < s * l := mul_pos hs hl
  linarith

end General

end Qgeo.ProjectorIneq

#print axioms Qgeo.ProjectorIneq.Q11
#print axioms Qgeo.ProjectorIneq.Q11_sharp
#print axioms Qgeo.ProjectorIneq.Q11_sharp_instance
#print axioms Qgeo.ProjectorIneq.hsSq_eq_sum
#print axioms Qgeo.ProjectorIneq.tL_eq_trace
#print axioms Qgeo.ProjectorIneq.proj_spec
#print axioms Qgeo.ProjectorIneq.step2_delta
#print axioms Qgeo.ProjectorIneq.step2_delta_sharp
#print axioms Qgeo.ProjectorIneq.step2_delta_sharp_instance
#print axioms Qgeo.ProjectorIneq.step2_t
#print axioms Qgeo.ProjectorIneq.step2_t_strong
#print axioms Qgeo.ProjectorIneq.step2_t_sharp
#print axioms Qgeo.ProjectorIneq.step2_t_sharp_instance
#print axioms Qgeo.ProjectorIneq.step2_good_point
#print axioms Qgeo.ProjectorIneq.pointwise_Q1
#print axioms Qgeo.ProjectorIneq.pointwise_Q1_inner_instance
#print axioms Qgeo.ProjectorIneq.pointwise_Q1_outer_instance
#print axioms Qgeo.ProjectorIneq.pointwise_Q1_instance_C2
#print axioms Qgeo.ProjectorIneq.tL_line
#print axioms Qgeo.ProjectorIneq.line_ne_zero
