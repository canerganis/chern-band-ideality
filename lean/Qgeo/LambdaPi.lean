import Mathlib
import Qgeo.CorollariesClosed

/-!
# Lemma `lem:lambdapi`: `λ_π` is well defined, `λ_π < π`, `λ_π ≥ 1/Λ`

Paper: `qgeo/paper/main.tex`. Definitions of `tr g`, `T`, `Λ² = max_k tr g` and of `λ_π` ("the
smallest radius of a disc that carries `∫ tr g = π`") lines 113 to 121; Lemma `lem:lambdapi`
lines 699 to 704.

## Where the cut is
The disc energy `E (ρ, c) = ∫_{D_ρ(c)} tr g` is an abstract function of a radius `ρ : ℝ` and a
centre `c` in a compact space `X` (on paper the torus `ℝ²/2πℤ²`). `λ_π` is **defined** here exactly
as line 121 defines it, `lambdaPi E = sInf {ρ ≥ 0 | ∃ c, E (ρ, c) = π}`. The properties of `E` that
stay hypotheses, each with its paper sentence (line 703):
* `Continuous E`: "The energy of a disc `D_ρ(c)` is continuous in `(ρ, c)`".
* `E (ρ, c) ≤ π ρ² Λ²` for `ρ ≥ 0`: "`E*(ρ) ≤ πρ²Λ²`" (disc area `πρ²`, `tr g ≤ Λ²`).
* the mean over `c` of `E (π, c)` (a probability measure `μ` on `X`, on paper normalised Lebesgue
  measure on the torus) equals `(π³/4π²)·2π(1+T)`, and `T ≥ 0` (line 121, from `C = 1`):
  "The mean over `c` of the energy of `D_π(c)` is `(π³/4π²) 2π(1+T)`".
From these alone the file proves: the set of admissible radii is closed and nonempty, its infimum
is a minimum (`lambdaPi_isLeast`), a disc of radius `λ_π` carrying `π` exists (`lambdaPi_centre`),
`0 < λ_π < π`, `1 ≤ λ_π²Λ²`, `Λ² > 0` and `1 ≤ λ_π √Λ²`. The paper's route through
`E*(ρ) = max_c E (ρ, c)` is also checked: `λ_π` is the least `ρ ≥ 0` with `E*(ρ) = π`
(`lambdaPi_isLeast_Estar`) and `E*(ρ) < π` below it (`lt_pi_of_lt_lambdaPi`).

## What stays on paper
Partly discharged: `discEnergy_le` proves the area bound for a density `0 ≤ f ≤ Λ²` on the plane
`ℂ`, but is not yet connected to a torus energy. Still on paper: the construction of `E` from `tr g` (Lebesgue integral of the periodic lift over a Euclidean disc),
and the three hypotheses above for that `E`: continuity, the area bound, the Fubini computation of
the mean (which needs that the open disc of radius `π` embeds in the torus, up to a null set).

## Findings
* Monotonicity of `E*` (claimed on line 703) is never used. `Λ > 0` is not used; it follows.
* Closedness: the paper says "the minimum exists". With "smallest radius of a disc that carries
  `π`" (line 121) the set is `{ρ | ∃ c, E(ρ,c) = π}`, the projection of a closed set along the
  compact factor, hence closed; the paper's proof instead uses `{ρ | E*(ρ) = π}`. The two have the
  same least element (proved here) but this needs that the max over `c` is attained and the
  intermediate value theorem in `ρ` for a fixed centre.
* The mean value step needs only `1 + T > 2/π` (`mean_gt_pi`), `T ≥ 0` is more than enough.
-/

open Real Set Topology MeasureTheory

namespace Qgeo.LambdaPi

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- The radii `ρ ≥ 0` of discs `D_ρ(c)` carrying energy `π` (main.tex line 121). -/
def piRadii (E : ℝ × X → ℝ) : Set ℝ := {ρ | 0 ≤ ρ ∧ ∃ c, E (ρ, c) = π}

/-- `λ_π`: the smallest radius of a disc that carries `∫ tr g = π` (main.tex line 121). -/
def lambdaPi (E : ℝ × X → ℝ) : ℝ := sInf (piRadii E)

/-- `E*(ρ) = max_c ∫_{D_ρ(c)} tr g` (main.tex line 703), as a supremum. -/
def Estar (E : ℝ × X → ℝ) (ρ : ℝ) : ℝ := sSup (range fun c => E (ρ, c))

/-- The hypotheses on the disc energy that stay on paper, in the form used for the minimum.
`big` is the consequence of the mean value step; `DiscHyp.of_mean` derives it from the mean. -/
structure DiscHyp (E : ℝ × X → ℝ) (Lsq : ℝ) : Prop where
  /-- "The energy of a disc `D_ρ(c)` is continuous in `(ρ,c)`" (line 703). -/
  cont : Continuous E
  /-- "`E*(ρ) ≤ πρ²Λ²`" (line 703). -/
  bound : ∀ ρ c, 0 ≤ ρ → E (ρ, c) ≤ π * ρ ^ 2 * Lsq
  /-- "`E*(π) > π`" (line 703). -/
  big : ∃ c, π < E (π, c)

variable {E : ℝ × X → ℝ} {Lsq : ℝ}

theorem E_zero_le (h : DiscHyp E Lsq) (c : X) : E (0, c) ≤ 0 := by
  have := h.bound 0 c le_rfl
  simpa using this

theorem piRadii_bddBelow : BddBelow (piRadii E) := ⟨0, fun _ hr => hr.1⟩

/-- Intermediate value theorem in the radius for a fixed centre. -/
theorem ivt (h : DiscHyp E Lsq) {ρ : ℝ} (hρ : 0 ≤ ρ) {c : X} (hc : π ≤ E (ρ, c)) :
    ∃ r ∈ Ioc 0 ρ, E (r, c) = π := by
  have hf : ContinuousOn (fun r => E (r, c)) (Icc 0 ρ) :=
    (h.cont.comp (by fun_prop : Continuous fun r : ℝ => (r, c))).continuousOn
  obtain ⟨r, hr, hfr⟩ :=
    intermediate_value_Icc hρ hf ⟨(E_zero_le h c).trans pi_pos.le, hc⟩
  have hfr' : E (r, c) = π := hfr
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, hr.2⟩, hfr'⟩
  rintro rfl
  have := E_zero_le h c
  linarith [pi_pos]

theorem piRadii_isClosed [CompactSpace X] (h : DiscHyp E Lsq) : IsClosed (piRadii E) := by
  have hC : IsClosed {p : ℝ × X | 0 ≤ p.1 ∧ E p = π} :=
    (isClosed_le continuous_const continuous_fst).inter (isClosed_eq h.cont continuous_const)
  have : piRadii E = Prod.fst '' {p : ℝ × X | 0 ≤ p.1 ∧ E p = π} := by
    ext ρ
    constructor
    · rintro ⟨h0, c, hc⟩
      exact ⟨(ρ, c), ⟨h0, hc⟩, rfl⟩
    · rintro ⟨⟨r, c⟩, ⟨h0, hc⟩, rfl⟩
      exact ⟨h0, c, hc⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ hC

theorem piRadii_nonempty (h : DiscHyp E Lsq) : ∃ r ∈ Ioo 0 π, r ∈ piRadii E := by
  obtain ⟨c, hc⟩ := h.big
  obtain ⟨r, hr, hEr⟩ := ivt h pi_pos.le hc.le
  have hrπ : r ≠ π := by
    rintro rfl
    linarith
  exact ⟨r, ⟨hr.1, lt_of_le_of_ne hr.2 hrπ⟩, hr.1.le, c, hEr⟩

/-- **Well defined**: the admissible radii have a least element, and it is `λ_π`. -/
theorem lambdaPi_isLeast [CompactSpace X] (h : DiscHyp E Lsq) :
    IsLeast (piRadii E) (lambdaPi E) := by
  obtain ⟨r, -, hr⟩ := piRadii_nonempty h
  exact ⟨(piRadii_isClosed h).csInf_mem ⟨r, hr⟩ piRadii_bddBelow,
    fun _ hs => csInf_le piRadii_bddBelow hs⟩

/-- A disc of radius `λ_π` carrying `π` exists (used at main.tex lines 433, 467, 838). -/
theorem lambdaPi_centre [CompactSpace X] (h : DiscHyp E Lsq) :
    ∃ c, E (lambdaPi E, c) = π :=
  (lambdaPi_isLeast h).1.2

theorem lambdaPi_lt_pi (h : DiscHyp E Lsq) : lambdaPi E < π := by
  obtain ⟨r, hr, hmem⟩ := piRadii_nonempty h
  exact (csInf_le piRadii_bddBelow hmem).trans_lt hr.2

theorem lambdaPi_pos [CompactSpace X] (h : DiscHyp E Lsq) : 0 < lambdaPi E := by
  obtain ⟨h0, c, hc⟩ := (lambdaPi_isLeast h).1
  refine lt_of_le_of_ne h0 ?_
  intro h1
  rw [← h1] at hc
  have := E_zero_le h c
  linarith [pi_pos]

/-- `π = E(λ_π, c) ≤ πλ_π²Λ²` (end of line 703), i.e. `λ_π²Λ² ≥ 1`. -/
theorem one_le_lambdaPi_sq_mul [CompactSpace X] (h : DiscHyp E Lsq) :
    1 ≤ lambdaPi E ^ 2 * Lsq := by
  obtain ⟨h0, c, hc⟩ := (lambdaPi_isLeast h).1
  have hb := h.bound _ c h0
  rw [hc] at hb
  have h2 : π * 1 ≤ π * (lambdaPi E ^ 2 * Lsq) := by
    rw [mul_one, ← mul_assoc]
    exact hb
  exact le_of_mul_le_mul_left h2 pi_pos

/-- `Λ² > 0` is a consequence, not an input. -/
theorem Lsq_pos [CompactSpace X] (h : DiscHyp E Lsq) : 0 < Lsq := by
  have h1 := one_le_lambdaPi_sq_mul h
  by_contra hL
  push_neg at hL
  nlinarith [sq_nonneg (lambdaPi E)]

/-- `λ_π ≥ 1/Λ` in the form of `Qgeo.CorollariesClosed`: `1 ≤ λ_π·√Λ²`. -/
theorem one_le_lambdaPi_mul_sqrt [CompactSpace X] (h : DiscHyp E Lsq) :
    1 ≤ lambdaPi E * Real.sqrt Lsq := by
  have h1 := one_le_lambdaPi_sq_mul h
  have hL := Lsq_pos h
  have hs : (lambdaPi E * Real.sqrt Lsq) ^ 2 = lambdaPi E ^ 2 * Lsq := by
    rw [mul_pow, Real.sq_sqrt hL.le]
  have h0 : 0 ≤ lambdaPi E * Real.sqrt Lsq :=
    mul_nonneg (lambdaPi_pos h).le (Real.sqrt_nonneg _)
  nlinarith [hs, h1]

/-- Helper (hypothesis `DiscHyp`, see `lem_lambdapi` for the paper form). The three hypotheses of `Qgeo.Corollaries` (`0 < Λ`, `1/Λ ≤ λ`, `λ < π`) with `Λ = √Λ²`. -/
theorem corollaries_form [CompactSpace X] (h : DiscHyp E Lsq) :
    0 < Real.sqrt Lsq ∧ 1 / Real.sqrt Lsq ≤ lambdaPi E ∧ lambdaPi E < π := by
  have hs : 0 < Real.sqrt Lsq := Real.sqrt_pos.mpr (Lsq_pos h)
  refine ⟨hs, ?_, lambdaPi_lt_pi h⟩
  rw [div_le_iff₀ hs]
  exact one_le_lambdaPi_mul_sqrt h

/-! ## The paper's route through `E*` -/

theorem exists_max [CompactSpace X] [Nonempty X] (hc : Continuous E) (ρ : ℝ) :
    ∃ c, ∀ c', E (ρ, c') ≤ E (ρ, c) := by
  obtain ⟨c, -, hc'⟩ := IsCompact.exists_isMaxOn isCompact_univ univ_nonempty
    (hc.comp (by fun_prop : Continuous fun c : X => (ρ, c))).continuousOn
  exact ⟨c, fun c' => isMaxOn_iff.mp hc' c' (mem_univ c')⟩

theorem Estar_eq {ρ : ℝ} {c : X}
    (hmax : ∀ c', E (ρ, c') ≤ E (ρ, c)) : Estar E ρ = E (ρ, c) := by
  refine IsGreatest.csSup_eq ⟨⟨c, rfl⟩, ?_⟩
  rintro _ ⟨c', rfl⟩
  exact hmax c'

/-- Below `λ_π` every disc carries less than `π` (so `E*(ρ) < π` for `0 ≤ ρ < λ_π`). -/
theorem lt_pi_of_lt_lambdaPi (h : DiscHyp E Lsq) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlt : ρ < lambdaPi E) (c : X) : E (ρ, c) < π := by
  by_contra hc
  push_neg at hc
  obtain ⟨r, hr, hEr⟩ := ivt h hρ hc
  have := csInf_le piRadii_bddBelow (⟨hr.1.le, c, hEr⟩ : r ∈ piRadii E)
  unfold lambdaPi at hlt
  linarith [hr.2]

/-- The paper's proof (line 703) takes the minimum of `{ρ | E*(ρ) = π}`; it is the same `λ_π`. -/
theorem lambdaPi_isLeast_Estar [CompactSpace X] [Nonempty X] (h : DiscHyp E Lsq) :
    IsLeast {ρ | 0 ≤ ρ ∧ Estar E ρ = π} (lambdaPi E) := by
  obtain ⟨⟨h0, c0, hc0⟩, hleast⟩ := lambdaPi_isLeast h
  refine ⟨⟨h0, ?_⟩, ?_⟩
  · obtain ⟨cm, hm⟩ := exists_max h.cont (lambdaPi E)
    rw [Estar_eq hm]
    have hge : π ≤ E (lambdaPi E, cm) := by
      rw [← hc0]
      exact hm c0
    rcases hge.lt_or_eq with hgt | heq
    · exfalso
      obtain ⟨r, hr, hEr⟩ := ivt h h0 hgt.le
      have hrne : r ≠ lambdaPi E := by
        rintro rfl
        linarith
      have := hleast ⟨hr.1.le, cm, hEr⟩
      exact hrne (le_antisymm hr.2 this)
    · exact heq.symm
  · rintro ρ ⟨hρ, hE⟩
    obtain ⟨cm, hm⟩ := exists_max h.cont ρ
    rw [Estar_eq hm] at hE
    exact hleast ⟨hρ, cm, hE⟩

/-! ## The mean value step (line 703) -/

/-- `(π³/4π²)·2π(1+T) = (π²/2)(1+T)`. -/
theorem mean_value_arith (T : ℝ) : π ^ 3 / (4 * π ^ 2) * (2 * π * (1 + T)) = π ^ 2 / 2 * (1 + T) := by
  have : π ≠ 0 := pi_ne_zero
  field_simp <;> ring

/-- `(π²/2)(1+T) > π` needs only `1 + T > 2/π`. -/
theorem mean_gt_pi {T : ℝ} (hT : 2 / π < 1 + T) : π < π ^ 2 / 2 * (1 + T) := by
  have h3 : 2 < (1 + T) * π := (div_lt_iff₀ pi_pos).mp hT
  nlinarith [pi_pos]

/-- `T ≥ 0` (line 121) is enough. -/
theorem two_div_pi_lt_one_add {T : ℝ} (hT : 0 ≤ T) : 2 / π < 1 + T := by
  have : 2 / π < 1 := (div_lt_one pi_pos).mpr (by linarith [pi_gt_three])
  linarith

/-- The maximum is at least the mean: from the mean value display to `E*(π) > π`. -/
theorem big_of_mean [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hc : Continuous E) {T : ℝ} (hT : 0 ≤ T)
    (hmean : ∫ c, E (π, c) ∂μ = π ^ 3 / (4 * π ^ 2) * (2 * π * (1 + T))) :
    ∃ c, π < E (π, c) := by
  have hcont : Continuous fun c : X => E (π, c) :=
    hc.comp (by fun_prop : Continuous fun c : X => (π, c))
  have hint : Integrable (fun c : X => E (π, c)) μ :=
    integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  obtain ⟨c, hc'⟩ := exists_integral_le hint
  refine ⟨c, lt_of_lt_of_le ?_ hc'⟩
  rw [hmean, mean_value_arith]
  exact mean_gt_pi (two_div_pi_lt_one_add hT)

theorem DiscHyp.of_mean [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hc : Continuous E)
    (hb : ∀ ρ c, 0 ≤ ρ → E (ρ, c) ≤ π * ρ ^ 2 * Lsq) {T : ℝ} (hT : 0 ≤ T)
    (hmean : ∫ c, E (π, c) ∂μ = π ^ 3 / (4 * π ^ 2) * (2 * π * (1 + T))) : DiscHyp E Lsq :=
  ⟨hc, hb, big_of_mean μ hc hT hmean⟩

/-- **Lemma `lem:lambdapi`** (main.tex 699 to 704). For a disc energy `E` on a compact space of
centres that is continuous, bounded by `πρ²Λ²`, and whose mean at radius `π` is
`(π³/4π²)·2π(1+T)` with `T ≥ 0`: `λ_π` is the least admissible radius (well defined), it is
attained by a disc, `0 < λ_π < π`, and `λ_π ≥ 1/Λ` as `1 ≤ λ_π·√Λ²`. The hypotheses on `E` stay on
paper (see the module docstring). -/
theorem lem_lambdapi [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hc : Continuous E)
    (hb : ∀ ρ c, 0 ≤ ρ → E (ρ, c) ≤ π * ρ ^ 2 * Lsq) {T : ℝ} (hT : 0 ≤ T)
    (hmean : ∫ c, E (π, c) ∂μ = π ^ 3 / (4 * π ^ 2) * (2 * π * (1 + T))) :
    IsLeast (piRadii E) (lambdaPi E) ∧ 0 < lambdaPi E ∧ lambdaPi E < π ∧
      1 ≤ lambdaPi E * Real.sqrt Lsq := by
  have h := DiscHyp.of_mean μ hc hb hT hmean
  exact ⟨lambdaPi_isLeast h, lambdaPi_pos h, lambdaPi_lt_pi h, one_le_lambdaPi_mul_sqrt h⟩

/-! ## Toward the concrete energy: the area bound for a density on the plane

The first hypothesis that can be discharged from a density: for `0 ≤ f ≤ Λ²` on `ℂ ≅ ℝ²`
(Euclidean discs, not the sup-metric squares of `ℝ × ℝ`), `∫_{D_ρ(c)} f ≤ πρ²Λ²`. No continuity
or measurability of `f` is needed (a non-integrable `f` has integral `0` in Lean). -/

/-- `∫_{D_ρ(c)} f` for a density `f` on the plane `ℂ ≅ ℝ²`. -/
def discEnergy (f : ℂ → ℝ) (p : ℝ × ℂ) : ℝ := ∫ z in Metric.ball p.2 p.1, f z

theorem volume_real_ball (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (Metric.ball c ρ) = π * ρ ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ, ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- "`E*(ρ) ≤ πρ²Λ²`" (line 703) for the energy of a density with `0 ≤ f ≤ Λ²`. -/
theorem discEnergy_le {f : ℂ → ℝ} {Lsq : ℝ} (h0 : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ Lsq)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (c : ℂ) : discEnergy f (ρ, c) ≤ π * ρ ^ 2 * Lsq := by
  have hfin : volume (Metric.ball c ρ) < ⊤ := measure_ball_lt_top
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f) (C := Lsq) hfin
    (fun z _ => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]; exact hle z)
  rw [volume_real_ball c hρ] at h
  calc discEnergy f (ρ, c) ≤ ‖discEnergy f (ρ, c)‖ := Real.le_norm_self _
    _ ≤ Lsq * (π * ρ ^ 2) := h
    _ = π * ρ ^ 2 * Lsq := by ring

/-! ## Plugging into `Qgeo.CorollariesClosed` -/

/-- `prop:logbound`, range `d` half (main.tex 290 to 292) with `lam := λ_π`: the hypotheses
`1 ≤ lam·√Λ²` and `lam < π` of `CorollariesClosed.logbound_range` are discharged by
`lem_lambdapi` for a disc energy bounded by this band's `Λ² = b.Lsq`. The conclusion does not
mention `λ_π`; what enters is `1/Λ < π`. -/
theorem logbound_range_lambdaPi {N d : ℕ} (b : Qgeo.CorollariesClosed.Band N d) (hN : 2 ≤ N)
    [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hc : Continuous E)
    (hb : ∀ ρ c, 0 ≤ ρ → E (ρ, c) ≤ π * ρ ^ 2 * b.Lsq) {T : ℝ} (hT : 0 ≤ T)
    (hmean : ∫ c, E (π, c) ∂μ = π ^ 3 / (4 * π ^ 2) * (2 * π * (1 + T))) {c0 : ℝ}
    (hc0 : 0 < c0) (hP : c0 / (b.Lsq * Real.log (2 * π * Real.exp 1 * b.Lsq)) ≤ T) :
    2 * c0 * b.r ^ 2 / ((d : ℝ) ^ 2 * Real.log (π * Real.exp 1 * (d : ℝ) ^ 2 / b.r ^ 2)) ≤ T := by
  obtain ⟨-, -, hlt, hmul⟩ := lem_lambdapi μ hc hb hT hmean
  exact Qgeo.CorollariesClosed.logbound_range b hN hc0 hP hmul hlt

/-- `cor:R2`, range `d` half (main.tex 280 to 283) with `lam := λ_π`. Parent still assumed:
`thm:R`, `T ≥ c λ_π²`, now about the defined `λ_π`. `E` is tied to the band only through the
bound with `b.Lsq`; its construction from `tr g` stays on paper. -/
theorem corR2_lambdaPi {N d : ℕ} (b : Qgeo.CorollariesClosed.Band N d) (hN : 2 ≤ N)
    [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hc : Continuous E)
    (hb : ∀ ρ c, 0 ≤ ρ → E (ρ, c) ≤ π * ρ ^ 2 * b.Lsq) {T : ℝ} (hT : 0 ≤ T)
    (hmean : ∫ c, E (π, c) ∂μ = π ^ 3 / (4 * π ^ 2) * (2 * π * (1 + T))) {c : ℝ} (hc' : 0 < c)
    (hR : c * lambdaPi E ^ 2 ≤ T) : 2 * c / (d : ℝ) ^ 2 * b.r ^ 2 ≤ T :=
  Qgeo.CorollariesClosed.corR2_range_of_thmR b hN hc' hR
    (one_le_lambdaPi_mul_sqrt (DiscHyp.of_mean μ hc hb hT hmean))

/-! ## Non-vacuity: constant density on the torus `ℝ²/2πℤ²`

`tr g ≡ 1/(2π)` gives `∫_{D_ρ(c)} tr g = ρ²/2`, `∫_{torus} tr g = 2π` (`T = 0`), `Λ² = 1/(2π)`.
Then `λ_π = √(2π) < π` and `λ_π·Λ = 1`: the bound `λ_π ≥ 1/Λ` is attained. (As a band this density
is not realised by a smooth degree one map; it only shows the hypotheses are consistent.) -/

instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The torus of centres. -/
abbrev Torus := AddCircle (2 * π) × AddCircle (2 * π)

/-- Disc energy of the constant density `1/(2π)`. -/
def Econst : ℝ × Torus → ℝ := fun p => p.1 ^ 2 / 2

theorem Econst_cont : Continuous Econst := by
  unfold Econst
  fun_prop

theorem Econst_bound : ∀ ρ (c : Torus), 0 ≤ ρ → Econst (ρ, c) ≤ π * ρ ^ 2 * (1 / (2 * π)) := by
  intro ρ c _
  unfold Econst
  apply le_of_eq
  field_simp

/-- The mean over any probability measure on the torus (on paper normalised Lebesgue measure). -/
theorem Econst_mean (μ : Measure Torus) [IsProbabilityMeasure μ] :
    ∫ c, Econst (π, c) ∂μ =
      π ^ 3 / (4 * π ^ 2) * (2 * π * (1 + 0)) := by
  have hπ : π ≠ 0 := pi_ne_zero
  simp only [Econst, integral_const, probReal_univ, one_smul]
  field_simp
  ring

theorem Econst_hyp : DiscHyp Econst (1 / (2 * π)) :=
  DiscHyp.of_mean (Measure.dirac (0 : Torus)) Econst_cont Econst_bound le_rfl (Econst_mean _)

theorem piRadii_Econst : piRadii Econst = {Real.sqrt (2 * π)} := by
  ext ρ
  simp only [piRadii, Econst, mem_singleton_iff]
  constructor
  · rintro ⟨h0, -, hc⟩
    have : ρ ^ 2 = 2 * π := by linarith
    rw [← this, Real.sqrt_sq h0]
  · rintro rfl
    refine ⟨Real.sqrt_nonneg _, 0, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    ring

/-- `λ_π = √(2π)` for the constant density. -/
theorem lambdaPi_Econst : lambdaPi Econst = Real.sqrt (2 * π) := by
  rw [lambdaPi, piRadii_Econst, csInf_singleton]

/-- All conclusions of `lem_lambdapi` hold for the instance, and `λ_π ≥ 1/Λ` is an equality.
(`Econst` is constant in `c`, so the mean hypothesis holds for every probability measure; the
Dirac measure is used only as a concrete choice.) -/
theorem Econst_instance :
    IsLeast (piRadii Econst) (lambdaPi Econst) ∧ 0 < lambdaPi Econst ∧ lambdaPi Econst < π ∧
      1 ≤ lambdaPi Econst * Real.sqrt (1 / (2 * π)) ∧
      lambdaPi Econst * Real.sqrt (1 / (2 * π)) = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    lem_lambdapi (Measure.dirac (0 : Torus)) Econst_cont Econst_bound le_rfl (Econst_mean _)
  refine ⟨h1, h2, h3, h4, ?_⟩
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have h2π' : (2 * π : ℝ) ≠ 0 := by positivity
  rw [lambdaPi_Econst, ← Real.sqrt_mul h2π, mul_one_div_cancel h2π', Real.sqrt_one]

end

end Qgeo.LambdaPi

#print axioms Qgeo.LambdaPi.lem_lambdapi
#print axioms Qgeo.LambdaPi.lambdaPi_isLeast_Estar
#print axioms Qgeo.LambdaPi.corollaries_form
#print axioms Qgeo.LambdaPi.logbound_range_lambdaPi
#print axioms Qgeo.LambdaPi.corR2_lambdaPi
#print axioms Qgeo.LambdaPi.Econst_instance
#print axioms Qgeo.LambdaPi.lambdaPi_Econst
#print axioms Qgeo.LambdaPi.discEnergy_le
