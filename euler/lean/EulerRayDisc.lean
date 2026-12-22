import Qgeo.EulerMomentTrig

/-!
# Ray coordinates and the disc (E_proof 2.4)

E_proof 2.4: "the measure `|t| dt dθ/2π` on `[-1, 1] × [0, 2π)` pushes forward to `dz/π` on the unit
disc (each point twice, with half weight)", and `‖·‖₂` is the norm of `L²(B₁, dz/π)`.

* `rayMean_eq_disc`: for every continuous `F : ℝ² → ℝ`,
  `(1/2π) ∫_0^{2π} ∫_{-1}^{1} F(t cos θ, t sin θ) |t| dt dθ = (1/π) ∫_{|z| < 1} F(z) dz`,
  the right side a Lebesgue integral over the open unit disc of `ℝ²`. So `EulerMomentTrig.rayMean`
  is E_proof's `‖·‖₂²` for continuous integrands.
-/

open scoped Real
open MeasureTheory Set EulerMomentTrig

namespace EulerRayDisc

/-- `h(θ) = ∫_0^1 F(r cos θ, r sin θ) r dr`. -/
noncomputable def radial (F : ℝ × ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, F (r * Real.cos θ, r * Real.sin θ) * r

lemma radial_cont {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Continuous (radial F) := by
  have h : Continuous (Function.uncurry
      (fun θ r : ℝ => F (r * Real.cos θ, r * Real.sin θ) * r)) := by
    show Continuous (fun p : ℝ × ℝ => F (p.2 * Real.cos p.1, p.2 * Real.sin p.1) * p.2)
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

lemma radial_periodic (F : ℝ × ℝ → ℝ) : Function.Periodic (radial F) (2 * π) := by
  intro θ
  simp only [radial, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The ray integral splits into the two half rays `θ` and `θ + π`. -/
lemma ray_split {F : ℝ × ℝ → ℝ} (hF : Continuous F) (θ : ℝ) :
    ∫ t in (-1 : ℝ)..1, F (t * Real.cos θ, t * Real.sin θ) * |t|
      = radial F θ + radial F (θ + π) := by
  have hc : Continuous (fun t : ℝ => F (t * Real.cos θ, t * Real.sin θ) * |t|) := by fun_prop
  have hneg : ∫ t in (-1 : ℝ)..0, F (t * Real.cos θ, t * Real.sin θ) * |t| = radial F (θ + π) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      (fun t : ℝ => F (t * Real.cos θ, t * Real.sin θ) * |t|)
    rw [neg_zero] at h
    rw [← h]
    unfold radial
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at hr
    simp only [abs_neg, abs_of_nonneg hr.1, Real.cos_add_pi, Real.sin_add_pi, neg_mul, mul_neg]
  have hpos : ∫ t in (0 : ℝ)..1, F (t * Real.cos θ, t * Real.sin θ) * |t| = radial F θ := by
    unfold radial
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [abs_of_nonneg ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), hneg, hpos]
  exact add_comm _ _

/-- The ray coordinate mean in terms of `radial`. -/
theorem rayMean_eq_radial {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    rayMean (fun θ t => F (t * Real.cos θ, t * Real.sin θ))
      = (1 / π) * ∫ θ in (0 : ℝ)..2 * π, radial F θ := by
  have hR := radial_cont hF
  have hR2 : Continuous (fun θ => radial F (θ + π)) := hR.comp (continuous_id.add continuous_const)
  have e1 : ∫ θ in (0 : ℝ)..2 * π, radial F (θ + π) = ∫ θ in (0 : ℝ)..2 * π, radial F θ := by
    rw [intervalIntegral.integral_comp_add_right (radial F) π]
    have h := (radial_periodic F).intervalIntegral_add_eq π 0
    rw [zero_add] at h
    rw [zero_add, show 2 * π + π = π + 2 * π by ring, h]
  unfold rayMean
  simp_rw [ray_split hF]
  rw [intervalIntegral.integral_add (hR.intervalIntegrable _ _) (hR2.intervalIntegrable _ _), e1]
  ring

/-- Polar coordinates: `∫_{|z| < 1} F = ∫_0^{2π} radial F`. -/
theorem disc_eq_radial {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, F z = ∫ θ in (0 : ℝ)..2 * π, radial F θ := by
  have hD : MeasurableSet {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [← integral_indicator hD, ← integral_comp_polarCoord_symm]
  have hT : MeasurableSet (polarCoord.target) := polarCoord.open_target.measurableSet
  have e : EqOn (fun p : ℝ × ℝ => p.1 • {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}.indicator F
        (polarCoord.symm p))
      ((Ioo (0 : ℝ) 1 ×ˢ univ).indicator
        (fun p : ℝ × ℝ => F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) * p.1))
      polarCoord.target := by
    rintro ⟨r, θ⟩ hp
    rw [polarCoord_target] at hp
    have hr : 0 < r := hp.1
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases h1 : r < 1
    · have hin : (r * Real.cos θ, r * Real.sin θ) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} := by
        show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1
        rw [hsq]
        nlinarith
      have hin2 : (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨⟨hr, h1⟩, mem_univ _⟩
      rw [indicator_of_mem hin, indicator_of_mem hin2]
      exact mul_comm _ _
    · have h1' : 1 ≤ r := not_lt.1 h1
      have hout : (r * Real.cos θ, r * Real.sin θ) ∉ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} := by
        show ¬ (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1
        rw [hsq, not_lt]
        nlinarith
      have hout2 : (r, θ) ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun h => h1 h.1.2
      rw [indicator_of_notMem hout, indicator_of_notMem hout2, mul_zero]
  rw [setIntegral_congr_fun hT e, setIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
  have hs : polarCoord.target ∩ (Ioo (0 : ℝ) 1 ×ˢ univ) = Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π := by
    rw [polarCoord_target]
    ext ⟨r, θ⟩
    simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_univ, and_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h4⟩, h2⟩
    · rintro ⟨⟨h1, h4⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h1, h4⟩
  rw [hs, Measure.volume_eq_prod, ← setIntegral_prod_swap]
  have hint : IntegrableOn (fun z : ℝ × ℝ => F (z.swap.1 * Real.cos z.swap.2,
      z.swap.1 * Real.sin z.swap.2) * z.swap.1) (Ioo (-π) π ×ˢ Ioo (0 : ℝ) 1)
      ((volume : Measure ℝ).prod volume) := by
    have hc : Continuous (fun z : ℝ × ℝ => F (z.swap.1 * Real.cos z.swap.2,
        z.swap.1 * Real.sin z.swap.2) * z.swap.1) := by fun_prop
    rw [← Measure.volume_eq_prod]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [setIntegral_prod _ hint]
  simp only [Prod.swap_prod_mk]
  have hp := (radial_periodic F).intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring] at hp
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  rw [← hp, intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
  show ∫ r in Ioo (0 : ℝ) 1, F (r * Real.cos θ, r * Real.sin θ) * r = radial F θ
  rw [radial, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- **E_proof 2.4.** For continuous `F`, the ray coordinate mean equals the mean over the unit disc
for `dz/π`: `(1/2π) ∫_0^{2π} ∫_{-1}^{1} F(t u_θ) |t| dt dθ = (1/π) ∫_{|z| < 1} F(z) dz`. -/
theorem rayMean_eq_disc {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    rayMean (fun θ t => F (t * Real.cos θ, t * Real.sin θ))
      = (1 / π) * ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, F z := by
  rw [rayMean_eq_radial hF, disc_eq_radial hF]

end EulerRayDisc

#print axioms EulerRayDisc.rayMean_eq_disc
