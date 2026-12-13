import Mathlib

/-!
# Weighted Cauchy Schwarz, Step 2 of the unconditional appendix

This file proves, as a theorem, the Cauchy Schwarz line of Step 2 of the paper
(`qgeo/paper/app_unconditional.tex`, line 233):

  `|∫_{Ω_j} ∂_z w'_j| ≤ (π/2)^{1/2} T_j^{1/2} I_j^{1/2}`,

with `e = (2/π) |∂_z w'|² / (1 + |w'|²)²` (setup (S2), line 9), `T = ∫_torus e` and
`I = ∫_Ω (1 + |w'|²)²`. In `Qgeo.RangeFreeSplit` this line is the field `cs` of `HypSplit`,
an assumption; `cs_of_le` and `cs_eventually` below give it in exactly that shape.

## Abstract form

A measure space `(α, μ)`, a set `Ω`, complex functions `g` (role of `∂_z w'`) and `w` (role of
`w'`), the density `e g w x = (2/π) ‖g x‖² / (1 + ‖w x‖²)²` and the weight
`W w x = (1 + ‖w x‖²)²`. Then (`norm_setIntegral_le`)

  `‖∫ x in Ω, g x ∂μ‖ ≤ √(π/2) · √(∫ x in Ω, e g w x ∂μ) · √(∫ x in Ω, W w x ∂μ)`.

Proof: `‖∫ g‖ ≤ ∫ ‖g‖ = ∫ u v` with `u = ‖g‖/(1+‖w‖²) = √((π/2) e)` and `v = 1+‖w‖² = √W`,
then Hölder with `p = q = 2`.

## Hypotheses, and why they are the right ones

Mathlib's Bochner integral is `0` for a non integrable function, so the statement must carry
integrability hypotheses. Exactly two are assumed:

* `IntegrableOn (e g w) Ω μ`. Needed: otherwise `∫_Ω e = 0`, the right side is `0`, and the
  left side can be positive.
* `IntegrableOn (W w) Ω μ`. Needed for the same reason.

Nothing else is assumed. No integrability or measurability of `g` or `w`: if `g` is not
integrable on `Ω`, the left side is `0` and the bound is trivial; the measurability of `u` and
`v` is recovered from the two hypotheses through `u = √((π/2) e)`, `v = √W`. Conversely, if
`g` is a.e. strongly measurable, the two hypotheses force `g` to be integrable on `Ω`
(Hölder), so then the left side is the true integral. `Ω` need not be measurable.

The paper's setting provides both hypotheses: `Ω_j = torus \ ((c_j + λ_j Ō) ∪ X_j)` has finite
area, `e_j` is a continuous (smooth) function on the compact torus, hence bounded and
integrable, and on `Ω_j` the weight satisfies `(1 + |w'_j|²)² ≤ (1 + ω_+²)²` (line 228), so it
is bounded on a set of finite measure.

## What stays on paper

* The identity of (S2) that the excess density equals `(2/π) |∂_z w|² / (1 + |w|²)²`.
* That `T_j` is the integral of `e_j` over the whole torus and `e_j ≥ 0`, which gives
  `∫_{Ω_j} e_j ≤ T_j` (the hypothesis `hT` of `cs_of_le`).
* The identification of `g` with `∂_z w'_j` and of `w` with `w'_j`, and of the measure with
  Lebesgue measure `d²k` on the torus.
-/

open MeasureTheory Filter

namespace Qgeo.WeightedCS

/-- The density `e = (2/π) ‖g‖² / (1 + ‖w‖²)²` of (S2). -/
noncomputable def e {α : Type*} (g w : α → ℂ) (x : α) : ℝ :=
  (2 / Real.pi) * ‖g x‖ ^ 2 / (1 + ‖w x‖ ^ 2) ^ 2

/-- The weight `(1 + ‖w‖²)²` whose integral over `Ω` is `I`. -/
noncomputable def W {α : Type*} (w : α → ℂ) (x : α) : ℝ :=
  (1 + ‖w x‖ ^ 2) ^ 2

lemma one_add_pos {α : Type*} (w : α → ℂ) (x : α) : 0 < 1 + ‖w x‖ ^ 2 := by positivity

/-- `u² = (π/2) e` with `u = ‖g‖ / (1 + ‖w‖²)`. -/
lemma u_sq {α : Type*} (g w : α → ℂ) (x : α) :
    (‖g x‖ / (1 + ‖w x‖ ^ 2)) ^ 2 = Real.pi / 2 * e g w x := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hv : (1 + ‖w x‖ ^ 2) ≠ 0 := (one_add_pos w x).ne'
  unfold e
  field_simp

lemma u_eq_sqrt {α : Type*} (g w : α → ℂ) (x : α) :
    ‖g x‖ / (1 + ‖w x‖ ^ 2) = Real.sqrt (Real.pi / 2 * e g w x) := by
  rw [← u_sq, Real.sqrt_sq]
  exact div_nonneg (norm_nonneg _) (one_add_pos w x).le

lemma v_eq_sqrt {α : Type*} (w : α → ℂ) (x : α) :
    1 + ‖w x‖ ^ 2 = Real.sqrt (W w x) := by
  unfold W
  rw [Real.sqrt_sq (one_add_pos w x).le]

/-- Main inequality, for an arbitrary measure. -/
theorem norm_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (g w : α → ℂ)
    (he : Integrable (e g w) μ) (hW : Integrable (W w) μ) :
    ‖∫ x, g x ∂μ‖ ≤
      Real.sqrt (Real.pi / 2) * Real.sqrt (∫ x, e g w x ∂μ) * Real.sqrt (∫ x, W w x ∂μ) := by
  -- measurability of `u` and `v` from the hypotheses alone
  have hum : AEStronglyMeasurable (fun x => ‖g x‖ / (1 + ‖w x‖ ^ 2)) μ := by
    have h1 : AEStronglyMeasurable (fun x => Real.sqrt (Real.pi / 2 * e g w x)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (he.aestronglyMeasurable.const_mul (Real.pi / 2))
    exact h1.congr (Eventually.of_forall fun x => (u_eq_sqrt g w x).symm)
  have hvm : AEStronglyMeasurable (fun x => 1 + ‖w x‖ ^ 2) μ := by
    have h1 : AEStronglyMeasurable (fun x => Real.sqrt (W w x)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hW.aestronglyMeasurable
    exact h1.congr (Eventually.of_forall fun x => (v_eq_sqrt w x).symm)
  -- membership in L²
  have hu2 : MemLp (fun x => ‖g x‖ / (1 + ‖w x‖ ^ 2)) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hum]
    exact (he.const_mul (Real.pi / 2)).congr
      (Eventually.of_forall fun x => (u_sq g w x).symm)
  have hv2 : MemLp (fun x => 1 + ‖w x‖ ^ 2) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hvm]
    exact hW
  -- Hölder with p = q = 2
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => div_nonneg (norm_nonneg (g x)) (one_add_pos w x).le)
    (Eventually.of_forall fun x => (one_add_pos w x).le) hu2 hv2
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hH
  have hprod : (fun x => ‖g x‖ / (1 + ‖w x‖ ^ 2) * (1 + ‖w x‖ ^ 2)) = fun x => ‖g x‖ := by
    funext x
    exact div_mul_cancel₀ _ (one_add_pos w x).ne'
  have hint : ∫ x, (‖g x‖ / (1 + ‖w x‖ ^ 2)) ^ 2 ∂μ = Real.pi / 2 * ∫ x, e g w x ∂μ := by
    simp_rw [u_sq]
    exact integral_const_mul _ _
  rw [hprod, hint, Real.sqrt_mul (by positivity)] at hH
  exact (norm_integral_le_integral_norm g).trans hH

/-- Main inequality, set version: the paper line with `Ω` in place of `Ω_j`. -/
theorem norm_setIntegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (Ω : Set α)
    (g w : α → ℂ) (he : IntegrableOn (e g w) Ω μ) (hW : IntegrableOn (W w) Ω μ) :
    ‖∫ x in Ω, g x ∂μ‖ ≤
      Real.sqrt (Real.pi / 2) * Real.sqrt (∫ x in Ω, e g w x ∂μ) *
        Real.sqrt (∫ x in Ω, W w x ∂μ) :=
  norm_integral_le (μ.restrict Ω) g w he hW

/-- The field `cs` of `Qgeo.RangeFreeSplit.HypSplit`, for one index: if `A = ‖∫_Ω g‖`,
`∫_Ω e ≤ T` and `I = ∫_Ω (1 + ‖w‖²)²`, then `A ≤ √(π/2) √T √I`. -/
theorem cs_of_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (Ω : Set α)
    (g w : α → ℂ) (A T I : ℝ)
    (he : IntegrableOn (e g w) Ω μ) (hW : IntegrableOn (W w) Ω μ)
    (hA : A = ‖∫ x in Ω, g x ∂μ‖) (hT : ∫ x in Ω, e g w x ∂μ ≤ T)
    (hI : I = ∫ x in Ω, W w x ∂μ) :
    A ≤ Real.sqrt (Real.pi / 2) * Real.sqrt T * Real.sqrt I := by
  subst hA hI
  refine (norm_setIntegral_le μ Ω g w he hW).trans ?_
  gcongr

/-- The field `cs` of `Qgeo.RangeFreeSplit.HypSplit` verbatim, for sequences `Ω j`, `g j`,
`w j` whose hypotheses hold eventually. -/
theorem cs_eventually {α : Type*} [MeasurableSpace α] (μ : Measure α) (Ω : ℕ → Set α)
    (g w : ℕ → α → ℂ) (A T I : ℕ → ℝ)
    (h : ∀ᶠ j in atTop, IntegrableOn (e (g j) (w j)) (Ω j) μ ∧
      IntegrableOn (W (w j)) (Ω j) μ ∧ A j = ‖∫ x in Ω j, g j x ∂μ‖ ∧
      ∫ x in Ω j, e (g j) (w j) x ∂μ ≤ T j ∧ I j = ∫ x in Ω j, W (w j) x ∂μ) :
    ∀ᶠ j in atTop, A j ≤ Real.sqrt (Real.pi / 2) * Real.sqrt (T j) * Real.sqrt (I j) := by
  filter_upwards [h] with j hj
  exact cs_of_le μ (Ω j) (g j) (w j) (A j) (T j) (I j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1
    hj.2.2.2.2

/-! ## Sanity: the bound is attained, so it is not vacuous and `√(π/2)` cannot be lowered

One point of mass `1`, `Ω = univ`, `w = 1` (so `1 + ‖w‖² = 2`, the weight exponent is
tested) and `g = 4 = (1 + ‖w‖²)²`, so that `u = ‖g‖/(1+‖w‖²) = 2 = v` (the equality case of
Cauchy Schwarz). Then `∫ g = 4`, `∫ e = (2/π) · 16 / 4 = 8/π`, `∫ W = 4`, and
`√(π/2) · √(8/π) · √4 = 2 · 2 = 4`. -/

lemma sanity_lhs :
    ‖∫ x in (Set.univ : Set Unit), (fun _ : Unit => (4 : ℂ)) x ∂(Measure.dirac ())‖ = 4 := by
  simp [Measure.restrict_univ]

lemma sanity_e :
    ∫ x in (Set.univ : Set Unit),
        e (fun _ : Unit => (4 : ℂ)) (fun _ : Unit => (1 : ℂ)) x ∂(Measure.dirac ()) =
      8 / Real.pi := by
  rw [Measure.restrict_univ, integral_dirac]
  unfold e
  simp only [norm_one]
  rw [show ‖(4 : ℂ)‖ = 4 by simp]
  ring

lemma sanity_W :
    ∫ x in (Set.univ : Set Unit), W (fun _ : Unit => (1 : ℂ)) x ∂(Measure.dirac ()) = 4 := by
  rw [Measure.restrict_univ, integral_dirac]
  unfold W
  norm_num

/-- Equality case: the hypotheses of `norm_setIntegral_le` hold and both sides equal `4`. -/
theorem sanity_equality :
    IntegrableOn (e (fun _ : Unit => (4 : ℂ)) (fun _ : Unit => (1 : ℂ))) Set.univ
        (Measure.dirac ()) ∧
      IntegrableOn (W (fun _ : Unit => (1 : ℂ))) Set.univ (Measure.dirac ()) ∧
      ‖∫ x in (Set.univ : Set Unit), (fun _ : Unit => (4 : ℂ)) x ∂(Measure.dirac ())‖ =
        Real.sqrt (Real.pi / 2) *
          Real.sqrt (∫ x in (Set.univ : Set Unit),
            e (fun _ : Unit => (4 : ℂ)) (fun _ : Unit => (1 : ℂ)) x ∂(Measure.dirac ())) *
          Real.sqrt (∫ x in (Set.univ : Set Unit),
            W (fun _ : Unit => (1 : ℂ)) x ∂(Measure.dirac ())) := by
  refine ⟨Integrable.of_finite.integrableOn, Integrable.of_finite.integrableOn, ?_⟩
  rw [sanity_lhs, sanity_e, sanity_W]
  have hp : 0 < Real.pi := Real.pi_pos
  have h1 : Real.sqrt (Real.pi / 2) * Real.sqrt (8 / Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / 2 * (8 / Real.pi) = (2 : ℝ) ^ 2 by field_simp <;> ring,
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2]
  norm_num

/-- The constant is sharp: any `c < √(π/2)` fails on the equality case. -/
theorem constant_sharp (c : ℝ) (hc : c < Real.sqrt (Real.pi / 2)) :
    ¬ (‖∫ x in (Set.univ : Set Unit), (fun _ : Unit => (4 : ℂ)) x ∂(Measure.dirac ())‖ ≤
        c * Real.sqrt (∫ x in (Set.univ : Set Unit),
            e (fun _ : Unit => (4 : ℂ)) (fun _ : Unit => (1 : ℂ)) x ∂(Measure.dirac ())) *
          Real.sqrt (∫ x in (Set.univ : Set Unit),
            W (fun _ : Unit => (1 : ℂ)) x ∂(Measure.dirac ()))) := by
  intro h
  have heq := sanity_equality.2.2
  have hpos : 0 < Real.sqrt (∫ x in (Set.univ : Set Unit),
            e (fun _ : Unit => (4 : ℂ)) (fun _ : Unit => (1 : ℂ)) x ∂(Measure.dirac ())) *
          Real.sqrt (∫ x in (Set.univ : Set Unit),
            W (fun _ : Unit => (1 : ℂ)) x ∂(Measure.dirac ())) := by
    rw [sanity_e, sanity_W]
    have hp : 0 < Real.pi := Real.pi_pos
    positivity
  rw [heq, mul_assoc, mul_assoc] at h
  exact absurd (le_of_mul_le_mul_right h hpos) (not_le.mpr hc)

end Qgeo.WeightedCS

#print axioms Qgeo.WeightedCS.norm_integral_le
#print axioms Qgeo.WeightedCS.norm_setIntegral_le
#print axioms Qgeo.WeightedCS.cs_of_le
#print axioms Qgeo.WeightedCS.cs_eventually
#print axioms Qgeo.WeightedCS.sanity_equality
#print axioms Qgeo.WeightedCS.constant_sharp
