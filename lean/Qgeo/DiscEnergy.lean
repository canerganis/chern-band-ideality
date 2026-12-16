import Mathlib
import Qgeo.LambdaPi

/-!
# The concrete disc energy of `tr g` and Lemma `lem:lambdapi` without hypotheses on it

Paper: `qgeo/paper/main.tex`. Definitions of `tr g`, `T`, `Λ²`, `λ_π` lines 113 to 121; Lemma
`lem:lambdapi` and its proof lines 699 to 704. `Qgeo.LambdaPi.lem_lambdapi` proves the lemma for an
abstract energy `E` with three properties as hypotheses; this file builds `E` from the density and
proves all three, so the lemma holds for every admissible density.

## Setting
`f = tr g` lifted to the plane `ℂ ≅ ℝ²` (`k = k_x + i k_y`, `emb`), `Density f Λ²`: `f` measurable,
`0 ≤ f ≤ Λ²`, `2π` periodic in `k_x` and in `k_y`. `T` is defined by `∫_{cell} f = 2π(1+T)` over
the period cell `cellR = (0,2π]²` (line 121). The disc energy is
`E(ρ, c) = Qgeo.LambdaPi.discEnergy f (ρ, c) = ∫_{|z - c| < ρ} f` (Euclidean discs of `ℂ`).

## Results
* (a) `area_bound`: `E(ρ,c) ≤ πρ²Λ²` (line 703).
* (b) `continuous_discEnergy`: `E` is jointly continuous in `(ρ, c)` (line 703), for any bounded
  measurable `f ≥ 0` (dominated convergence; the circle `|z - c| = ρ` is null).
* (c) `integral_cell_discEnergy`: `∫_{cell} E(ρ, c) dc = πρ² ∫_{cell} f` for every `ρ ≥ 0`, and
  `mean_discEnergy`: the cell average of `E(π, ·)` is `(π·π²/4π²) ∫_{cell} f` (line 703).
* (d) `lem_lambdapi_density`: `λ_π` (least radius of a disc carrying `π`, centres anywhere in the
  plane) is attained, `0 < λ_π < π`, `1 ≤ λ_π √Λ²`, for every `Density f Λ²` with `T ≥ 0`.
  Centres are taken in the closed cell `[0,2π]²` (compact) for `lem_lambdapi`; `piRadii_Ecell`
  proves the admissible radii are the same as for all centres of the plane (periodicity).
* Non-vacuity: `fcos k = (1 + cos k_x)/(2π)`, nonconstant, `Λ² = 1/π`, `T = 0` (`fcos_instance`).

## What the proof at line 703 needs beyond the paper's words
* No embedding of the disc of radius `π` in the torus is needed for the mean: with `E` the integral
  of the periodic lift over a Euclidean disc, Fubini and periodicity give the mean for every radius.
  (If `E` meant an integral over a subset of the torus, discs of radius `> π` would overlap.)
* Continuity of `tr g` is not used anywhere; bounded measurable suffices for (a), (b), (c), (d).
* `f ≥ 0` enters only as the lower half of `|f| ≤ Λ²` (domination in (b), integrability in (c))
  and in the area bound (a); no sign argument is needed. Monotonicity of `E*` is not used.

## What stays on paper
That `tr g` of a smooth band satisfies `Density` (measurability, `tr g ≤ Λ²` with
`Λ² = max tr g`, periodicity) and `T ≥ 0` (from `C = 1`, line 121); the identification of `tr g`
with the band is not formalised here.
-/

open Real Set Topology MeasureTheory Filter

namespace Qgeo.DiscEnergy

open Qgeo.LambdaPi (discEnergy piRadii lambdaPi volume_real_ball discEnergy_le)

noncomputable section

/-! ## Coordinates and the period cell -/

/-- Coordinates `k = (k_x, k_y) ↦ k_x + i k_y` on the plane. -/
def emb (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

theorem continuous_emb : Continuous emb := by
  unfold emb
  fun_prop

theorem emb_add_re (a b : ℝ) : emb (a + 2 * π, b) = emb (a, b) + 2 * π := by
  simp only [emb]
  push_cast
  ring

theorem emb_add_im (a b : ℝ) : emb (a, b + 2 * π) = emb (a, b) + 2 * π * Complex.I := by
  simp only [emb]
  push_cast
  ring

/-- One period cell `(0, 2π]²` of the torus `ℝ²/2πℤ²` (main.tex line 121, `∫_Tor`). -/
def cellR : Set (ℝ × ℝ) := Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π)

theorem measurableSet_cellR : MeasurableSet cellR := measurableSet_Ioc.prod measurableSet_Ioc

theorem volume_cellR : volume cellR = ENNReal.ofReal (2 * π) * ENNReal.ofReal (2 * π) := by
  rw [cellR, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero]

theorem volume_cellR_ne_top : volume cellR ≠ ⊤ := by
  rw [volume_cellR]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem volume_cellR_ne_zero : volume cellR ≠ 0 := by
  rw [volume_cellR]
  have : ENNReal.ofReal (2 * π) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact two_pi_pos
  exact mul_ne_zero this this

theorem volume_real_cellR : volume.real cellR = 4 * π ^ 2 := by
  rw [measureReal_def, volume_cellR, ENNReal.toReal_mul, ENNReal.toReal_ofReal two_pi_pos.le]
  ring

instance : IsFiniteMeasure (volume.restrict cellR) :=
  isFiniteMeasure_restrict.2 volume_cellR_ne_top

theorem integrableOn_cellR {g : ℝ × ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ p, |g p| ≤ C) : IntegrableOn g cellR :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC p)

/-! ## The setting: a periodic density bounded by `Λ²` -/

/-- The hypotheses of main.tex lines 113 to 121 on `f = tr g`, lifted to the plane `ℂ ≅ ℝ²`:
measurable, `0 ≤ f ≤ Λ²`, `2π` periodic in both variables. (Continuity of `tr g` is not needed.) -/
structure Density (f : ℂ → ℝ) (Lsq : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ z, 0 ≤ f z
  le : ∀ z, f z ≤ Lsq
  per_re : ∀ z, f (z + 2 * π) = f z
  per_im : ∀ z, f (z + 2 * π * Complex.I) = f z

variable {f : ℂ → ℝ} {Lsq : ℝ}

theorem Density.Lsq_nonneg (hf : Density f Lsq) : 0 ≤ Lsq := (hf.nonneg 0).trans (hf.le 0)

theorem Density.abs_le (hf : Density f Lsq) (z : ℂ) : |f z| ≤ Lsq := by
  rw [abs_of_nonneg (hf.nonneg z)]
  exact hf.le z

/-! ## Disc energy as an integral over a fixed disc -/

/-- `∫_{D_ρ(c)} f = ∫_{|w| < ρ} f(c + w)` (translation invariance of Lebesgue measure). -/
theorem discEnergy_translate (f : ℂ → ℝ) (ρ : ℝ) (c : ℂ) :
    discEnergy f (ρ, c) = ∫ w in Metric.ball (0 : ℂ) ρ, f (c + w) := by
  have h1 := integral_indicator (μ := volume) (f := f)
    (measurableSet_ball : MeasurableSet (Metric.ball c ρ))
  have h2 := integral_indicator (μ := volume) (f := fun w => f (c + w))
    (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℂ) ρ))
  have hiff : ∀ w : ℂ, c + w ∈ Metric.ball c ρ ↔ w ∈ Metric.ball (0 : ℂ) ρ := by
    intro w
    simp [Metric.mem_ball, dist_eq_norm]
  have h3 : ∀ w : ℂ, (Metric.ball c ρ).indicator f (c + w) =
      (Metric.ball (0 : ℂ) ρ).indicator (fun w => f (c + w)) w := by
    intro w
    by_cases hw : w ∈ Metric.ball (0 : ℂ) ρ
    · rw [Set.indicator_of_mem ((hiff w).2 hw), Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (mt (hiff w).1 hw), Set.indicator_of_notMem hw]
  calc discEnergy f (ρ, c) = ∫ z, (Metric.ball c ρ).indicator f z := h1.symm
    _ = ∫ w, (Metric.ball c ρ).indicator f (c + w) :=
        (integral_add_left_eq_self (μ := volume) _ c).symm
    _ = ∫ w, (Metric.ball (0 : ℂ) ρ).indicator (fun w => f (c + w)) w :=
        integral_congr_ae (Eventually.of_forall h3)
    _ = ∫ w in Metric.ball (0 : ℂ) ρ, f (c + w) := h2

theorem discEnergy_per_re (hf : Density f Lsq) (ρ : ℝ) (c : ℂ) :
    discEnergy f (ρ, c + 2 * π) = discEnergy f (ρ, c) := by
  rw [discEnergy_translate, discEnergy_translate]
  congr 1
  funext w
  rw [show c + 2 * (π : ℂ) + w = (c + w) + 2 * π by ring, hf.per_re]

theorem discEnergy_per_im (hf : Density f Lsq) (ρ : ℝ) (c : ℂ) :
    discEnergy f (ρ, c + 2 * π * Complex.I) = discEnergy f (ρ, c) := by
  rw [discEnergy_translate, discEnergy_translate]
  congr 1
  funext w
  rw [show c + 2 * (π : ℂ) * Complex.I + w = (c + w) + 2 * π * Complex.I by ring, hf.per_im]

/-! ## (a) The area bound -/

/-- (a) "`E*(ρ) ≤ πρ²Λ²`" (main.tex line 703); this is `Qgeo.LambdaPi.discEnergy_le`. -/
theorem area_bound (hf : Density f Lsq) {ρ : ℝ} (hρ : 0 ≤ ρ) (c : ℂ) :
    discEnergy f (ρ, c) ≤ π * ρ ^ 2 * Lsq :=
  discEnergy_le hf.nonneg hf.le hρ c

/-! ## (b) Joint continuity in `(ρ, c)` -/

/-- (b) "The energy of a disc `D_ρ(c)` is continuous in `(ρ,c)`" (main.tex line 703), for any
measurable density with `0 ≤ f ≤ Λ²` (no continuity, no periodicity of `f` needed): dominated
convergence, the boundary circle being a null set. -/
theorem continuous_discEnergy (hmeas : Measurable f) (h0 : ∀ z, 0 ≤ f z)
    (hle : ∀ z, f z ≤ Lsq) : Continuous (discEnergy f) := by
  have hL : 0 ≤ Lsq := (h0 0).trans (hle 0)
  have heq : discEnergy f = fun p : ℝ × ℂ => ∫ z, (Metric.ball p.2 p.1).indicator f z := by
    funext p
    exact (integral_indicator measurableSet_ball).symm
  rw [heq, continuous_iff_continuousAt]
  intro p0
  apply continuousAt_of_dominated
    (bound := (Metric.ball p0.2 (|p0.1| + 2)).indicator (fun _ => Lsq))
  · exact Eventually.of_forall fun p => (hmeas.indicator measurableSet_ball).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds p0 one_pos] with p hp
    refine Eventually.of_forall fun z => ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    by_cases hz : z ∈ Metric.ball p.2 p.1
    · have hz' : z ∈ Metric.ball p0.2 (|p0.1| + 2) := by
        rw [Metric.mem_ball] at hz ⊢
        have h1 := dist_triangle z p.2 p0.2
        have h2 : p.1 ≤ |p0.1| + 1 := by
          have h3 := hp.1
          rw [Real.dist_eq] at h3
          have h4 := (abs_sub_lt_iff.mp h3).1
          linarith [le_abs_self p0.1]
        linarith [hp.2]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz', Real.norm_eq_abs,
        abs_of_nonneg (h0 z)]
      exact hle z
    · rw [Set.indicator_of_notMem hz, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hL) z
  · exact (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const measure_ball_lt_top.ne)
  · have hnull : volume (Metric.sphere p0.2 p0.1) = 0 := Measure.addHaar_sphere volume p0.2 p0.1
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
    rw [Metric.mem_sphere] at hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hopen : IsOpen {p : ℝ × ℂ | dist z p.2 < p.1} :=
        isOpen_lt (continuous_const.dist continuous_snd) continuous_fst
      have hmem : {p : ℝ × ℂ | dist z p.2 < p.1} ∈ 𝓝 p0 :=
        hopen.mem_nhds (by simpa [dist_comm] using hlt)
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ × ℂ => f z) p0).congr ?_
      filter_upwards [hmem] with p hp
      have hzp : z ∈ Metric.ball p.2 p.1 := by
        rw [Metric.mem_ball]
        exact hp
      rw [Set.indicator_of_mem hzp]
    · have hopen : IsOpen {p : ℝ × ℂ | p.1 < dist z p.2} :=
        isOpen_lt continuous_fst (continuous_const.dist continuous_snd)
      have hmem : {p : ℝ × ℂ | p.1 < dist z p.2} ∈ 𝓝 p0 :=
        hopen.mem_nhds (by simpa [dist_comm] using hgt)
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ × ℂ => (0 : ℝ)) p0).congr ?_
      filter_upwards [hmem] with p hp
      have hzp : z ∉ Metric.ball p.2 p.1 := by
        rw [Metric.mem_ball, not_lt]
        exact hp.le
      rw [Set.indicator_of_notMem hzp]

/-! ## (c) The mean value identity -/

/-- Shifting the integration window of a `2π` periodic function. -/
theorem shift_Ioc {h : ℝ → ℝ} (hh : Function.Periodic h (2 * π)) (b : ℝ) :
    ∫ y in Ioc 0 (2 * π), h (y + b) = ∫ y in Ioc 0 (2 * π), h y := by
  have h2 : (0 : ℝ) ≤ 2 * π := two_pi_pos.le
  rw [← intervalIntegral.integral_of_le h2, ← intervalIntegral.integral_of_le h2,
    intervalIntegral.integral_comp_add_right h b]
  have := hh.intervalIntegral_add_eq b 0
  rw [zero_add] at this
  rw [zero_add, show 2 * π + b = b + 2 * π by ring]
  exact this

/-- The integral over the period cell of a translate of a doubly periodic function. -/
theorem cell_shift (hf : Density f Lsq) (w : ℂ) :
    ∫ p in cellR, f (emb p + w) = ∫ p in cellR, f (emb p) := by
  have e1 : ∫ p in cellR, f (emb p + w) =
      ∫ x in Ioc 0 (2 * π), ∫ y in Ioc 0 (2 * π), f (emb (x, y) + w) :=
    setIntegral_prod (fun p : ℝ × ℝ => f (emb p + w))
      (integrableOn_cellR (hf.meas.comp (continuous_emb.add continuous_const).measurable)
        (fun p => hf.abs_le _))
  have e2 : ∫ p in cellR, f (emb p) =
      ∫ x in Ioc 0 (2 * π), ∫ y in Ioc 0 (2 * π), f (emb (x, y)) :=
    setIntegral_prod (fun p : ℝ × ℝ => f (emb p))
      (integrableOn_cellR (hf.meas.comp continuous_emb.measurable) (fun p => hf.abs_le _))
  rw [e1, e2]
  have key : ∀ x y : ℝ, emb (x, y) + w = emb (x + w.re, y + w.im) := by
    intro x y
    apply Complex.ext <;> simp [emb]
  set H : ℝ → ℝ := fun x => ∫ y in Ioc 0 (2 * π), f (emb (x, y)) with hH
  have hHper : Function.Periodic H (2 * π) := by
    intro x
    show (∫ y in Ioc 0 (2 * π), f (emb (x + 2 * π, y))) = ∫ y in Ioc 0 (2 * π), f (emb (x, y))
    congr 1
    funext y
    rw [emb_add_re, hf.per_re]
  have inner : ∀ x, ∫ y in Ioc 0 (2 * π), f (emb (x, y) + w) = H (x + w.re) := by
    intro x
    have hper : Function.Periodic (fun y => f (emb (x + w.re, y))) (2 * π) := fun y => by
      show f (emb (x + w.re, y + 2 * π)) = f (emb (x + w.re, y))
      rw [emb_add_im, hf.per_im]
    have := shift_Ioc hper w.im
    calc ∫ y in Ioc 0 (2 * π), f (emb (x, y) + w)
        = ∫ y in Ioc 0 (2 * π), f (emb (x + w.re, y + w.im)) := by simp_rw [key]
      _ = H (x + w.re) := this
  calc ∫ x in Ioc 0 (2 * π), ∫ y in Ioc 0 (2 * π), f (emb (x, y) + w)
      = ∫ x in Ioc 0 (2 * π), H (x + w.re) := by
        congr 1
        funext x
        exact inner x
    _ = ∫ x in Ioc 0 (2 * π), H x := shift_Ioc hHper w.re

/-- (c), unnormalised and for every radius: `∫_{cell} E(ρ, c) dc = πρ² ∫_{cell} f`. Fubini and
translation invariance; the disc need not embed in the torus (the energy of a disc is the integral
of the periodic lift over a Euclidean disc). -/
theorem integral_cell_discEnergy (hf : Density f Lsq) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ p in cellR, discEnergy f (ρ, emb p) = π * ρ ^ 2 * ∫ p in cellR, f (emb p) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hInt : Integrable (Function.uncurry fun (p : ℝ × ℝ) (w : ℂ) => f (emb p + w))
      ((volume.restrict cellR).prod (volume.restrict (Metric.ball (0 : ℂ) ρ))) := by
    refine Integrable.of_bound ?_ Lsq (Eventually.of_forall fun q => ?_)
    · exact (hf.meas.comp ((continuous_emb.comp continuous_fst).add
        continuous_snd).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hf.abs_le _
  calc ∫ p in cellR, discEnergy f (ρ, emb p)
      = ∫ p in cellR, ∫ w in Metric.ball (0 : ℂ) ρ, f (emb p + w) := by
        congr 1
        funext p
        exact discEnergy_translate f ρ (emb p)
    _ = ∫ w in Metric.ball (0 : ℂ) ρ, ∫ p in cellR, f (emb p + w) := integral_integral_swap hInt
    _ = ∫ w in Metric.ball (0 : ℂ) ρ, ∫ p in cellR, f (emb p) := by
        congr 1
        funext w
        exact cell_shift hf w
    _ = π * ρ ^ 2 * ∫ p in cellR, f (emb p) := by
        rw [setIntegral_const, volume_real_ball 0 hρ, smul_eq_mul]

/-- (c) The mean value identity (main.tex line 703, "The mean over `c` of the energy of `D_π(c)` is
`(π³/4π²) 2π(1+T)`"): the average over the period cell of `E(π, c)` is `(π·π²/(4π²)) ∫_{cell} f`. -/
theorem mean_discEnergy (hf : Density f Lsq) :
    (1 / volume.real cellR) * ∫ p in cellR, discEnergy f (π, emb p) =
      π * π ^ 2 / (4 * π ^ 2) * ∫ p in cellR, f (emb p) := by
  rw [integral_cell_discEnergy hf pi_pos.le, volume_real_cellR]
  ring

/-! ## (d) Centres in a compact space and `lem:lambdapi` -/

/-- Centres: the closed period cell `[0, 2π]²`. -/
abbrev Centres := Icc (0 : ℝ) (2 * π) × Icc (0 : ℝ) (2 * π)

/-- A centre as a point of the plane. -/
def ctr (x : Centres) : ℂ := emb (x.1.1, x.2.1)

theorem continuous_ctr : Continuous ctr :=
  continuous_emb.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

/-- The disc energy with centres in the closed cell. -/
def Ecell (f : ℂ → ℝ) (q : ℝ × Centres) : ℝ := discEnergy f (q.1, ctr q.2)

/-- Every centre in the plane has a representative in the closed cell with the same energy. -/
theorem exists_centre (hf : Density f Lsq) (ρ : ℝ) (c : ℂ) :
    ∃ x : Centres, discEnergy f (ρ, ctr x) = discEnergy f (ρ, c) := by
  set g : ℂ → ℝ := fun c => discEnergy f (ρ, c) with hg
  have hg1 : Function.Periodic g (2 * π : ℂ) := fun c => discEnergy_per_re hf ρ c
  have hg2 : Function.Periodic g (2 * π * Complex.I : ℂ) := fun c => discEnergy_per_im hf ρ c
  have h2π := two_pi_pos
  set n : ℤ := ⌊c.re / (2 * π)⌋ with hn
  set m : ℤ := ⌊c.im / (2 * π)⌋ with hm
  set c' : ℂ := c - (n : ℂ) * (2 * π : ℂ) - (m : ℂ) * (2 * π * Complex.I : ℂ) with hc'
  have hgc : g c' = g c := by
    rw [hc', hg2.sub_int_mul_eq m, hg1.sub_int_mul_eq n]
  have hre : c'.re = c.re - n * (2 * π) := by simp [hc']
  have him : c'.im = c.im - m * (2 * π) := by simp [hc']
  have hn1 : (n : ℝ) ≤ c.re / (2 * π) := Int.floor_le _
  have hn2 : c.re / (2 * π) < n + 1 := Int.lt_floor_add_one _
  have hm1 : (m : ℝ) ≤ c.im / (2 * π) := Int.floor_le _
  have hm2 : c.im / (2 * π) < m + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2π] at hn1 hm1
  rw [div_lt_iff₀ h2π] at hn2 hm2
  refine ⟨(⟨c'.re, ?_, ?_⟩, ⟨c'.im, ?_, ?_⟩), ?_⟩
  · rw [hre]; linarith
  · rw [hre]; linarith
  · rw [him]; linarith
  · rw [him]; linarith
  · have : ctr (⟨c'.re, by rw [hre]; constructor <;> linarith⟩,
        ⟨c'.im, by rw [him]; constructor <;> linarith⟩) = c' := Complex.re_add_im c'
    rw [this]
    exact hgc

/-- The minimum over the closed cell is the minimum over all centres in the plane. -/
theorem piRadii_Ecell (hf : Density f Lsq) : piRadii (Ecell f) = piRadii (discEnergy f) := by
  ext ρ
  constructor
  · rintro ⟨h0, x, hx⟩
    exact ⟨h0, ctr x, hx⟩
  · rintro ⟨h0, c, hc⟩
    obtain ⟨x, hx⟩ := exists_centre hf ρ c
    exact ⟨h0, x, by simp only [Ecell]; rw [hx, hc]⟩

theorem lambdaPi_Ecell (hf : Density f Lsq) : lambdaPi (Ecell f) = lambdaPi (discEnergy f) := by
  unfold lambdaPi
  rw [piRadii_Ecell hf]

theorem continuous_Ecell (hf : Density f Lsq) : Continuous (Ecell f) :=
  (continuous_discEnergy hf.meas hf.nonneg hf.le).comp
    (continuous_fst.prodMk (continuous_ctr.comp continuous_snd))

/-- Projection of the plane coordinates onto the closed cell (the identity on the cell). -/
def proj (p : ℝ × ℝ) : Centres :=
  (projIcc 0 (2 * π) two_pi_pos.le p.1, projIcc 0 (2 * π) two_pi_pos.le p.2)

theorem continuous_proj : Continuous proj :=
  (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)

theorem ctr_proj {p : ℝ × ℝ} (hp : p ∈ cellR) : ctr (proj p) = emb p := by
  simp only [ctr, proj, projIcc_of_mem _ (Ioc_subset_Icc_self hp.1),
    projIcc_of_mem _ (Ioc_subset_Icc_self hp.2)]

/-- Normalised Lebesgue measure of the period cell, carried to the closed cell. -/
def μcell : Measure Centres := (volume cellR)⁻¹ • (volume.restrict cellR).map proj

instance : IsProbabilityMeasure μcell := by
  constructor
  rw [μcell, Measure.smul_apply, Measure.map_apply continuous_proj.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel volume_cellR_ne_zero volume_cellR_ne_top]

theorem integral_μcell {G : Centres → ℝ} (hG : Continuous G) :
    ∫ x, G x ∂μcell = (1 / volume.real cellR) * ∫ p in cellR, G (proj p) := by
  rw [μcell, integral_smul_measure,
    integral_map continuous_proj.measurable.aemeasurable hG.aestronglyMeasurable, smul_eq_mul,
    ENNReal.toReal_inv, one_div, measureReal_def]

/-- The mean hypothesis of `Qgeo.LambdaPi.lem_lambdapi`, proved for `Ecell f` and the normalised
measure on the cell, with `T` defined by `∫_{cell} f = 2π(1+T)` (main.tex line 121). -/
theorem mean_Ecell (hf : Density f Lsq) {T : ℝ}
    (hT : ∫ p in cellR, f (emb p) = 2 * π * (1 + T)) :
    ∫ c, Ecell f (π, c) ∂μcell = π ^ 3 / (4 * π ^ 2) * (2 * π * (1 + T)) := by
  have hG : Continuous fun c : Centres => Ecell f (π, c) :=
    (continuous_Ecell hf).comp (continuous_const.prodMk continuous_id)
  rw [integral_μcell hG]
  have : ∫ p in cellR, Ecell f (π, proj p) = ∫ p in cellR, discEnergy f (π, emb p) :=
    setIntegral_congr_fun measurableSet_cellR fun p hp => by
      simp only [Ecell]
      rw [ctr_proj hp]
  rw [this, mean_discEnergy hf, hT]
  ring

/-- **Lemma `lem:lambdapi`** (main.tex 699 to 704) for the concrete disc energy
`E(ρ, c) = ∫_{D_ρ(c)} f` of a density `f = tr g` lifted to the plane: measurable, `0 ≤ f ≤ Λ²`,
`2π` periodic in both variables, `T` defined by `∫_{cell} f = 2π(1+T)` (line 121) and `T ≥ 0`.
`λ_π` is the least radius over **all** centres of the plane: it is attained (well defined),
`0 < λ_π < π`, and `1 ≤ λ_π·√Λ²`. No property of the disc energy is assumed. -/
theorem lem_lambdapi_density (hf : Density f Lsq) {T : ℝ}
    (hT : ∫ p in cellR, f (emb p) = 2 * π * (1 + T)) (hT0 : 0 ≤ T) :
    IsLeast (piRadii (discEnergy f)) (lambdaPi (discEnergy f)) ∧ 0 < lambdaPi (discEnergy f) ∧
      lambdaPi (discEnergy f) < π ∧ 1 ≤ lambdaPi (discEnergy f) * Real.sqrt Lsq := by
  have h := Qgeo.LambdaPi.lem_lambdapi μcell (continuous_Ecell hf)
    (fun ρ c hρ => area_bound hf hρ (ctr c)) hT0 (mean_Ecell hf hT)
  rw [lambdaPi_Ecell hf, piRadii_Ecell hf] at h
  exact h

/-- The disc of radius `λ_π` carrying `π` (main.tex lines 433, 467, 838), centre in the plane. -/
theorem lambdaPi_centre_density (hf : Density f Lsq) {T : ℝ}
    (hT : ∫ p in cellR, f (emb p) = 2 * π * (1 + T)) (hT0 : 0 ≤ T) :
    ∃ c : ℂ, discEnergy f (lambdaPi (discEnergy f), c) = π :=
  (lem_lambdapi_density hf hT hT0).1.1.2

/-! ## Non-vacuity: a nonconstant density -/

/-- `f(k) = (1 + cos k_x)/(2π)`: nonconstant, `0 ≤ f ≤ 1/π`, `∫_{cell} f = 2π` (`T = 0`). -/
def fcos (z : ℂ) : ℝ := (1 + Real.cos z.re) / (2 * π)

theorem fcos_density : Density fcos (1 / π) where
  meas := by
    unfold fcos
    exact ((continuous_const.add (Real.continuous_cos.comp Complex.continuous_re)).div_const
      _).measurable
  nonneg z := by
    unfold fcos
    exact div_nonneg (by linarith [Real.neg_one_le_cos z.re]) two_pi_pos.le
  le z := by
    unfold fcos
    rw [div_le_div_iff₀ two_pi_pos pi_pos]
    nlinarith [Real.cos_le_one z.re, pi_pos]
  per_re z := by
    unfold fcos
    simp [Real.cos_add_two_pi]
  per_im z := by
    unfold fcos
    simp

theorem fcos_nonconst : fcos 0 ≠ fcos π := by
  unfold fcos
  simp only [Complex.zero_re, Real.cos_zero, Complex.ofReal_re, Real.cos_pi]
  rw [ne_eq, div_eq_div_iff two_pi_pos.ne' two_pi_pos.ne']
  intro h
  nlinarith [pi_pos]

theorem fcos_cell : ∫ p in cellR, fcos (emb p) = 2 * π * (1 + 0) := by
  have hint : IntegrableOn (fun p : ℝ × ℝ => fcos (emb p)) cellR :=
    integrableOn_cellR (fcos_density.meas.comp continuous_emb.measurable)
      (fun p => fcos_density.abs_le _)
  have e : ∫ p in cellR, fcos (emb p) =
      ∫ x in Ioc 0 (2 * π), ∫ _ in Ioc 0 (2 * π), (1 + Real.cos x) / (2 * π) := by
    have e0 : ∫ p in cellR, fcos (emb p) =
        ∫ x in Ioc 0 (2 * π), ∫ y in Ioc 0 (2 * π), fcos (emb (x, y)) :=
      setIntegral_prod (fun p : ℝ × ℝ => fcos (emb p)) hint
    have hre : ∀ x y : ℝ, fcos (emb (x, y)) = (1 + Real.cos x) / (2 * π) := by
      intro x y
      simp [fcos, emb]
    rw [e0]
    simp only [hre]
  rw [e]
  simp only [setIntegral_const, Real.volume_real_Ioc, sub_zero, smul_eq_mul]
  have h2 : (0 : ℝ) ≤ 2 * π := two_pi_pos.le
  rw [max_eq_left h2]
  have hcalc : ∀ x : ℝ, 2 * π * ((1 + Real.cos x) / (2 * π)) = 1 + Real.cos x := by
    intro x
    field_simp
  simp only [hcalc]
  rw [← intervalIntegral.integral_of_le h2,
    intervalIntegral.integral_add intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_cos]
  simp

/-- All hypotheses of `lem_lambdapi_density` hold together for the nonconstant `fcos`. -/
theorem fcos_instance :
    IsLeast (piRadii (discEnergy fcos)) (lambdaPi (discEnergy fcos)) ∧
      0 < lambdaPi (discEnergy fcos) ∧ lambdaPi (discEnergy fcos) < π ∧
      1 ≤ lambdaPi (discEnergy fcos) * Real.sqrt (1 / π) :=
  lem_lambdapi_density fcos_density fcos_cell le_rfl

/-- `T` from the density (main.tex line 121): `∫_{cell} f = 2π(1+T)`. -/
def Tof (f : ℂ → ℝ) : ℝ := (∫ p in cellR, f (emb p)) / (2 * π) - 1

/-- **Lemma `lem:lambdapi`** in the briefed form (main.tex 699 to 704): `f = tr g` continuous,
`0 ≤ f ≤ Λ²`, `2π` periodic in both variables, `T` defined from `f` (line 121) with `T ≥ 0`.
Corollary of `lem_lambdapi_density`, which needs only measurability. -/
theorem lem_lambdapi_continuous {f : ℂ → ℝ} {Lsq : ℝ} (hc : Continuous f) (h0 : ∀ z, 0 ≤ f z)
    (hle : ∀ z, f z ≤ Lsq) (hp1 : ∀ z, f (z + 2 * π) = f z)
    (hp2 : ∀ z, f (z + 2 * π * Complex.I) = f z) (hT0 : 0 ≤ Tof f) :
    IsLeast (piRadii (discEnergy f)) (lambdaPi (discEnergy f)) ∧ 0 < lambdaPi (discEnergy f) ∧
      lambdaPi (discEnergy f) < π ∧ 1 ≤ lambdaPi (discEnergy f) * Real.sqrt Lsq := by
  have h2 : (2 * π : ℝ) ≠ 0 := two_pi_pos.ne'
  refine lem_lambdapi_density ⟨hc.measurable, h0, hle, hp1, hp2⟩ ?_ hT0
  rw [Tof]
  first
    | (field_simp; done)
    | (field_simp; ring)

theorem continuous_fcos : Continuous fcos := by
  unfold fcos
  fun_prop

theorem Tof_fcos : Tof fcos = 0 := by
  rw [Tof, fcos_cell]
  have h2 : (2 * π : ℝ) ≠ 0 := two_pi_pos.ne'
  first
    | (field_simp; done)
    | (field_simp; ring)
    | simp [h2]

/-- All hypotheses of `lem_lambdapi_continuous` hold together for the nonconstant `fcos`. -/
theorem fcos_instance_continuous :
    IsLeast (piRadii (discEnergy fcos)) (lambdaPi (discEnergy fcos)) ∧
      0 < lambdaPi (discEnergy fcos) ∧ lambdaPi (discEnergy fcos) < π ∧
      1 ≤ lambdaPi (discEnergy fcos) * Real.sqrt (1 / π) :=
  lem_lambdapi_continuous continuous_fcos fcos_density.nonneg fcos_density.le
    fcos_density.per_re fcos_density.per_im Tof_fcos.ge

end

end Qgeo.DiscEnergy

#print axioms Qgeo.DiscEnergy.continuous_discEnergy
#print axioms Qgeo.DiscEnergy.integral_cell_discEnergy
#print axioms Qgeo.DiscEnergy.mean_discEnergy
#print axioms Qgeo.DiscEnergy.mean_Ecell
#print axioms Qgeo.DiscEnergy.lem_lambdapi_density
#print axioms Qgeo.DiscEnergy.fcos_instance
#print axioms Qgeo.DiscEnergy.area_bound
#print axioms Qgeo.DiscEnergy.piRadii_Ecell
#print axioms Qgeo.DiscEnergy.lambdaPi_centre_density
#print axioms Qgeo.DiscEnergy.lem_lambdapi_continuous
#print axioms Qgeo.DiscEnergy.fcos_instance_continuous
#print axioms Qgeo.DiscEnergy.fcos_nonconst
