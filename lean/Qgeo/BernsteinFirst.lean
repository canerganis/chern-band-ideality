import Qgeo.Bernstein
import Qgeo.BernsteinMatrix

/-!
# Bernstein's inequality, first order, and the first order case of Lemma `lem:bernsteinmatrix`

Paper: `qgeo/paper/main.tex`, Lemma `lem:bernsteinmatrix` (lines 685 to 690), case `|α| = 1`, which
is the hypothesis `hBx`, `hBy` of `BernsteinMatrix.trace_g_le_bernstein` (Lemma `lem:gradient`,
lines 692 to 697).

## Results

* `deriv_abs_le_of_trig_range` (scalar core, general form): a real trigonometric sum `ψ` with
  integer frequencies `|ωᵢ| ≤ d` and `m ≤ ψ ≤ M` on the whole line has `|ψ'(t₀)| ≤ d (M − m)/2`
  at every `t₀`. `bernstein_first_deriv_le_range` is the same for frequencies `0, …, d`.
* `first_sharp`, `first_sharp_general`: `ψ = sin(d t)`, `m = −1`, `M = 1` satisfies all hypotheses
  and `|ψ'(0)| = d = d (M − m)/2` (the constant `d/2` is attained, for every `d`).
* `gform_dx_abs_le`, `gform_dy_abs_le` (matrix form, quadratic form version): for the box
  polynomial `boxE d C` of `BernsteinMatrix` with numerical range of every `H(k)` in one fixed
  interval `[a, a + W]`: `|⟨u, ∂ᵢH(k) u⟩| ≤ (d/2) W ‖u‖²`, `∂ᵢ` being Mathlib's `deriv`.
* `opNorm_dx_le`, `opNorm_dy_le` (operator norm form): if moreover every `H(k)` is Hermitian and
  `0 ≤ W`, then `‖∂ᵢH(k)‖ ≤ d W / 2` for the operator `Matrix.toEuclideanCLM (∂ᵢH(k))` on
  `EuclideanSpace ℂ (Fin N)`, literally the shape of `hBx`, `hBy` of `trace_g_le_bernstein`
  (with `V = EuclideanSpace ℂ (Fin N)`, `dHx = toEuclideanCLM (∂ₓH(k))`, `d := (d : ℝ)`).
* `Ccos_dx_sharp`, `Ccos_opNorm_sharp`: `H = cos x` (`N = 1`, `d = 1`, `a = −1`, `W = 2`) satisfies
  all hypotheses, and at `x = π/2` both bounds are equalities (`= 1`).

## Proof of the scalar core

Fix `t₀`, put `R = (M − m)/2`. The odd part `r(θ) = (ψ(t₀+θ) − ψ(t₀−θ))/2 = ∑ bᵢ sin(ωᵢ θ)` has
`|r| ≤ R` and `r'(0) = ψ'(t₀) = ∑ bᵢ ωᵢ =: S`. Its square `r² = ∑ᵢⱼ (bᵢbⱼ/2)(cos((ωᵢ−ωⱼ)θ) −
cos((ωᵢ+ωⱼ)θ))` is a cosine sum with frequencies `≤ 2d` and values in `[0, R²]`. The Chebyshev
endpoint bound of `Qgeo.Bernstein` (`chebSum_bound_range`, i.e. Mathlib's Markov inequality at the
endpoint) at degree `2d` gives `−2 ∑ aₚ ωₚ² ≤ (2d)² R²`, and `∑ aₚ ωₚ² = −2 S²` by algebra. So
`S² ≤ d² R²`. No calculus beyond the first derivative of a trigonometric sum.

## Differences from the paper and the brief

* Only `|α| = 1` (and only pure partials `∂ₓ`, `∂ᵧ`); `|α| = 2` pure partials are in
  `Qgeo.BernsteinMatrix` (quadratic form). Higher `|α|` stays on paper.
* The operator norm form takes `0 ≤ W` explicitly. Without it the statement is false for `N = 0`
  (then `hW` holds for every `W`, while the norm is `0`); for `N ≥ 1` it follows from `hW`.
* Hermiticity is assumed for `H(k)` (paper's setting) and derived for `∂ᵢH(k)`.
-/

namespace Qgeo.BernsteinFirst

open Finset Matrix Qgeo.Bernstein Qgeo.BernsteinMatrix
open scoped InnerProductSpace

noncomputable section

/-! ## 1. Scalar core -/

section Scalar

variable {ι : Type*}

/-- Coefficients of the odd part of a trigonometric sum around `t₀`. -/
def oddCoeff (ω : ι → ℤ) (A B : ι → ℝ) (t₀ : ℝ) (i : ι) : ℝ :=
  B i * Real.cos ((ω i : ℝ) * t₀) - A i * Real.sin ((ω i : ℝ) * t₀)

theorem trig_odd_pair (A B w u v : ℝ) :
    (A * Real.cos (w * (u + v)) + B * Real.sin (w * (u + v)))
      - (A * Real.cos (w * (u - v)) + B * Real.sin (w * (u - v)))
      = 2 * ((B * Real.cos (w * u) - A * Real.sin (w * u)) * Real.sin (w * v)) := by
  rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ring

/-- Twice the odd part of a trigonometric sum around `t₀` is a sine sum. -/
theorem trigSum_sub (s : Finset ι) (ω : ι → ℤ) (A B : ι → ℝ) (t₀ θ : ℝ) :
    trigSum s ω A B (t₀ + θ) - trigSum s ω A B (t₀ - θ)
      = 2 * ∑ i ∈ s, oddCoeff ω A B t₀ i * Real.sin ((ω i : ℝ) * θ) := by
  unfold trigSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => trig_odd_pair (A i) (B i) (ω i : ℝ) t₀ θ)

/-- Index set of the square of a sine sum. -/
def sqSet (s : Finset ι) : Finset ((ι × ι) × Bool) := (s ×ˢ s) ×ˢ (Finset.univ : Finset Bool)

/-- Frequencies of the square: `ωᵢ + ωⱼ` (`true`) and `ωᵢ − ωⱼ` (`false`). -/
def sqFreq (ω : ι → ℤ) (p : (ι × ι) × Bool) : ℤ :=
  if p.2 then ω p.1.1 + ω p.1.2 else ω p.1.1 - ω p.1.2

/-- Cosine coefficients of the square: `−bᵢbⱼ/2` (`true`) and `bᵢbⱼ/2` (`false`). -/
def sqCoeff (b : ι → ℝ) (p : (ι × ι) × Bool) : ℝ :=
  if p.2 then -(b p.1.1 * b p.1.2) / 2 else b p.1.1 * b p.1.2 / 2

theorem sqFreq_natAbs_le (s : Finset ι) (ω : ι → ℤ) {d : ℕ} (hω : ∀ i ∈ s, (ω i).natAbs ≤ d) :
    ∀ p ∈ sqSet s, (sqFreq ω p).natAbs ≤ 2 * d := by
  rintro ⟨⟨i, j⟩, bb⟩ hp
  unfold sqSet at hp
  have h12 := (Finset.mem_product.mp (Finset.mem_product.mp hp).1)
  have h1 := hω i h12.1
  have h2 := hω j h12.2
  unfold sqFreq
  cases bb
  · simp only [Bool.false_eq_true, ite_false]
    have := Int.natAbs_sub_le (ω i) (ω j)
    omega
  · simp only [ite_true]
    have := Int.natAbs_add_le (ω i) (ω j)
    omega

theorem sin_mul_sin_pair (b c u v θ : ℝ) :
    -(b * c) / 2 * Real.cos ((u + v) * θ) + b * c / 2 * Real.cos ((u - v) * θ)
      = b * Real.sin (u * θ) * (c * Real.sin (v * θ)) := by
  rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

/-- The square of a sine sum as a cosine sum. -/
theorem sqSet_eval (s : Finset ι) (ω : ι → ℤ) (b : ι → ℝ) (θ : ℝ) :
    ∑ p ∈ sqSet s, sqCoeff b p * Real.cos ((sqFreq ω p : ℝ) * θ)
      = (∑ i ∈ s, b i * Real.sin ((ω i : ℝ) * θ)) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  unfold sqSet
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [sqCoeff, sqFreq, ite_true, Bool.false_eq_true, ite_false]
  push_cast
  exact sin_mul_sin_pair (b i) (b j) (ω i : ℝ) (ω j : ℝ) θ

theorem sq_weight_pair (b c u v : ℝ) :
    -(b * c) / 2 * (u + v) ^ 2 + b * c / 2 * (u - v) ^ 2 = -2 * (b * u * (c * v)) := by
  ring

/-- The weight `∑ aₚ ωₚ²` of the square is `−2 (∑ bᵢ ωᵢ)²`. -/
theorem sqSet_weight (s : Finset ι) (ω : ι → ℤ) (b : ι → ℝ) :
    ∑ p ∈ sqSet s, sqCoeff b p * (sqFreq ω p : ℝ) ^ 2
      = -2 * (∑ i ∈ s, b i * (ω i : ℝ)) ^ 2 := by
  rw [sq (∑ i ∈ s, b i * (ω i : ℝ)), Finset.sum_mul_sum, Finset.mul_sum]
  unfold sqSet
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [sqCoeff, sqFreq, ite_true, Bool.false_eq_true, ite_false]
  push_cast
  exact sq_weight_pair (b i) (b j) (ω i : ℝ) (ω j : ℝ)

/-- The derivative of a trigonometric sum is `∑ bᵢ ωᵢ` with the odd part coefficients. -/
theorem deriv_trigSum_eq (s : Finset ι) (ω : ι → ℤ) (A B : ι → ℝ) (t₀ : ℝ) :
    deriv (trigSum s ω A B) t₀ = ∑ i ∈ s, oddCoeff ω A B t₀ i * (ω i : ℝ) := by
  rw [(hasDerivAt_trigSum s ω A B t₀).deriv]
  unfold trigSum oddCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Bernstein's inequality, range form, for `trigSum`.** -/
theorem trigSum_deriv_abs_le_range (s : Finset ι) (ω : ι → ℤ) (A B : ι → ℝ) {d : ℕ}
    (hω : ∀ i ∈ s, (ω i).natAbs ≤ d) (m M : ℝ)
    (hlo : ∀ t : ℝ, m ≤ trigSum s ω A B t) (hhi : ∀ t : ℝ, trigSum s ω A B t ≤ M) (t₀ : ℝ) :
    |deriv (trigSum s ω A B) t₀| ≤ (d : ℝ) * (M - m) / 2 := by
  have hmM : m ≤ M := le_trans (hlo 0) (hhi 0)
  rcases eq_or_lt_of_le hmM with he | hlt
  · have hconst : trigSum s ω A B = fun _ : ℝ => m :=
      funext fun t => le_antisymm ((hhi t).trans (le_of_eq he.symm)) (hlo t)
    have hval : deriv (trigSum s ω A B) t₀ = 0 := by
      rw [hconst]
      exact (hasDerivAt_const t₀ m).deriv
    rw [hval, he, sub_self, mul_zero, zero_div, abs_zero]
  · have hRpos : 0 < (M - m) / 2 := by linarith
    have hodd : ∀ θ : ℝ, |∑ i ∈ s, oddCoeff ω A B t₀ i * Real.sin ((ω i : ℝ) * θ)|
        ≤ (M - m) / 2 := by
      intro θ
      have h := trigSum_sub s ω A B t₀ θ
      have h1 := hlo (t₀ + θ)
      have h2 := hlo (t₀ - θ)
      have h3 := hhi (t₀ + θ)
      have h4 := hhi (t₀ - θ)
      rw [abs_le]
      constructor
      · linarith
      · linarith
    have hsq : ∀ θ : ℝ,
        0 ≤ ∑ p ∈ sqSet s, sqCoeff (oddCoeff ω A B t₀) p * Real.cos ((sqFreq ω p : ℝ) * θ) ∧
        ∑ p ∈ sqSet s, sqCoeff (oddCoeff ω A B t₀) p * Real.cos ((sqFreq ω p : ℝ) * θ)
          ≤ ((M - m) / 2) ^ 2 := by
      intro θ
      rw [sqSet_eval]
      refine ⟨sq_nonneg _, ?_⟩
      have := pow_le_pow_left₀ (abs_nonneg _) (hodd θ) 2
      rwa [sq_abs] at this
    have key := chebSum_bound_range (sqSet s) (sqFreq ω) (sqCoeff (oddCoeff ω A B t₀))
      (sqFreq_natAbs_le s ω hω) 0 (((M - m) / 2) ^ 2) (pow_pos hRpos 2) hsq
    rw [sqSet_weight] at key
    push_cast at key
    rw [deriv_trigSum_eq]
    have hdR : 0 ≤ (d : ℝ) * ((M - m) / 2) := mul_nonneg (Nat.cast_nonneg d) hRpos.le
    have habs : |∑ i ∈ s, oddCoeff ω A B t₀ i * (ω i : ℝ)| ^ 2
        ≤ ((d : ℝ) * ((M - m) / 2)) ^ 2 := by
      rw [sq_abs]
      nlinarith
    have := (pow_le_pow_iff_left₀ (abs_nonneg _) hdR two_ne_zero).1 habs
    calc |∑ i ∈ s, oddCoeff ω A B t₀ i * (ω i : ℝ)| ≤ (d : ℝ) * ((M - m) / 2) := this
      _ = (d : ℝ) * (M - m) / 2 := by ring

/-- **Bernstein's inequality, first order, range form** (scalar core of Lemma
`lem:bernsteinmatrix`, `|α| = 1`, main.tex line 687; the paper's proof cites it). A real
trigonometric polynomial `ψ` with integer frequencies of absolute value at most `d` and with
`m ≤ ψ ≤ M` on the whole line has `|ψ'(t₀)| ≤ d (M − m) / 2` at every `t₀`. -/
theorem deriv_abs_le_of_trig_range (s : Finset ι) (ω : ι → ℤ) (A B : ι → ℝ) {d : ℕ}
    (hω : ∀ i ∈ s, (ω i).natAbs ≤ d) (ψ : ℝ → ℝ)
    (hψ : ∀ t : ℝ, ψ t
      = ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t) + B i * Real.sin ((ω i : ℝ) * t)))
    (m M : ℝ) (hlo : ∀ t : ℝ, m ≤ ψ t) (hhi : ∀ t : ℝ, ψ t ≤ M) (t₀ : ℝ) :
    |deriv ψ t₀| ≤ (d : ℝ) * (M - m) / 2 := by
  have hψeq : ψ = trigSum s ω A B := funext hψ
  subst hψeq
  exact trigSum_deriv_abs_le_range s ω A B hω m M hlo hhi t₀

end Scalar

/-- **Bernstein's inequality, first order, one variable, degree `d`.** -/
theorem bernstein_first_deriv_le_range (d : ℕ) (a b : ℕ → ℝ) (ψ : ℝ → ℝ)
    (hψ : ∀ t : ℝ, ψ t
      = ∑ k ∈ Finset.range (d + 1), (a k * Real.cos (k * t) + b k * Real.sin (k * t)))
    (m M : ℝ) (hlo : ∀ t : ℝ, m ≤ ψ t) (hhi : ∀ t : ℝ, ψ t ≤ M) (t₀ : ℝ) :
    |deriv ψ t₀| ≤ (d : ℝ) * (M - m) / 2 := by
  refine deriv_abs_le_of_trig_range (Finset.range (d + 1)) (fun k : ℕ => (k : ℤ)) a b ?_ ψ ?_
    m M hlo hhi t₀
  · intro k hk
    have hk' : k < d + 1 := Finset.mem_range.mp hk
    show ((k : ℕ) : ℤ).natAbs ≤ d
    omega
  · intro t
    rw [hψ t]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    show a k * Real.cos ((k : ℝ) * t) + b k * Real.sin ((k : ℝ) * t)
      = a k * Real.cos ((((k : ℕ) : ℤ) : ℝ) * t) + b k * Real.sin ((((k : ℕ) : ℤ) : ℝ) * t)
    rw [Int.cast_natCast]

/-! ## 2. Sharpness and non-vacuity of the scalar core -/

theorem deriv_sin_mul_zero (d : ℕ) :
    deriv (fun t : ℝ => Real.sin ((d : ℝ) * t)) 0 = d := by
  have h := (hasDerivAt_const_mul (d : ℝ) : HasDerivAt (fun x : ℝ => (d : ℝ) * x) d 0).sin
  rw [h.deriv, mul_zero, Real.cos_zero, one_mul]

/-- **Sharpness and non-vacuity** of `bernstein_first_deriv_le_range`: `ψ t = sin (d t)`
(coefficients `a = 0`, `b k = [k = d]`) with `m = −1`, `M = 1` satisfies every hypothesis and
`|ψ'(0)| = d = d (M − m)/2`. -/
theorem first_sharp (d : ℕ) :
    (∀ t : ℝ, Real.sin ((d : ℝ) * t)
      = ∑ k ∈ Finset.range (d + 1), ((fun _ : ℕ => (0 : ℝ)) k * Real.cos (k * t)
          + (fun k : ℕ => if k = d then (1 : ℝ) else 0) k * Real.sin (k * t))) ∧
    (∀ t : ℝ, -1 ≤ Real.sin ((d : ℝ) * t)) ∧ (∀ t : ℝ, Real.sin ((d : ℝ) * t) ≤ 1) ∧
    |deriv (fun t : ℝ => Real.sin ((d : ℝ) * t)) 0| = (d : ℝ) * (1 - -1) / 2 := by
  refine ⟨fun t => ?_, fun t => Real.neg_one_le_sin _, fun t => Real.sin_le_one _, ?_⟩
  · simp [ite_mul, Finset.sum_ite_eq', Finset.mem_range]
  · rw [deriv_sin_mul_zero, abs_of_nonneg (Nat.cast_nonneg d)]
    ring

/-- **Sharpness and non-vacuity** of `deriv_abs_le_of_trig_range` (one index, frequency `d`). -/
theorem first_sharp_general (d : ℕ) :
    (∀ i ∈ (Finset.univ : Finset Unit), ((fun _ : Unit => (d : ℤ)) i).natAbs ≤ d) ∧
    (∀ t : ℝ, Real.sin ((d : ℝ) * t)
      = ∑ i ∈ (Finset.univ : Finset Unit),
          ((fun _ : Unit => (0 : ℝ)) i * Real.cos ((((fun _ : Unit => (d : ℤ)) i : ℤ) : ℝ) * t)
          + (fun _ : Unit => (1 : ℝ)) i * Real.sin ((((fun _ : Unit => (d : ℤ)) i : ℤ) : ℝ) * t))) ∧
    (∀ t : ℝ, -1 ≤ Real.sin ((d : ℝ) * t)) ∧ (∀ t : ℝ, Real.sin ((d : ℝ) * t) ≤ 1) ∧
    |deriv (fun t : ℝ => Real.sin ((d : ℝ) * t)) 0| = (d : ℝ) * (1 - -1) / 2 := by
  refine ⟨fun i _ => by simp, fun t => by simp, fun t => Real.neg_one_le_sin _,
    fun t => Real.sin_le_one _, ?_⟩
  rw [deriv_sin_mul_zero, abs_of_nonneg (Nat.cast_nonneg d)]
  ring

/-! ## 3. Matrix form, quadratic form version -/

variable {N : ℕ}

/-- First partial in the first variable, Mathlib's `deriv`. -/
def dx (H : ℝ → ℝ → Ent N) (x y : ℝ) : Ent N := deriv (fun t => H t y) x

/-- First partial in the second variable, Mathlib's `deriv`. -/
def dy (H : ℝ → ℝ → Ent N) (x y : ℝ) : Ent N := deriv (fun t => H x t) y

theorem qL_dx (d : ℕ) (C : ℤ → ℤ → Ent N) (u : Fin N → ℂ) (x y : ℝ) :
    qL u (dx (boxE d C) x y) = deriv (fun t => qL u (boxE d C t y)) x := by
  unfold dx
  rw [(hasDerivAt_boxE_fst d C x y).deriv]
  exact ((qL u).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_boxE_fst d C x y)).deriv.symm

theorem qL_dy (d : ℕ) (C : ℤ → ℤ → Ent N) (u : Fin N → ℂ) (x y : ℝ) :
    qL u (dy (boxE d C) x y) = deriv (fun t => qL u (boxE d C x t)) y := by
  unfold dy
  rw [(hasDerivAt_boxE_snd d C x y).deriv]
  exact ((qL u).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_boxE_snd d C x y)).deriv.symm

/-- **Lemma `lem:bernsteinmatrix`, `α = (1,0)`** (main.tex line 687), quadratic form version: if
the numerical range of every `H(k)` lies in one fixed interval `[a, a + W]`, then
`|⟨u, ∂ₓH(k) u⟩| ≤ (d/2) W ‖u‖²` at every `k`. Only the bounds on the line through `k` in the
`x` direction are used. -/
theorem gform_dx_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (x y : ℝ) (u : Fin N → ℂ) :
    |gform (Matrix.of (dx (boxE d C) x y)) u| ≤ (d : ℝ) / 2 * W * nsq u := by
  rw [gform_of, qL_dx]
  obtain ⟨A, B, hAB⟩ := box_slice_fst d (fun m n => qc u (C m n)) y
  have h := deriv_abs_le_of_trig_range
    (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ))
    (fun p : ℤ × ℤ => p.1) A B (box_freq_fst d) (fun t => qL u (boxE d C t y))
    (fun t => (qL_boxE d C u t y).trans (hAB t)) (a * nsq u) ((a + W) * nsq u)
    (fun t => by rw [← gform_of]; exact (hW t y u).1)
    (fun t => by rw [← gform_of]; exact (hW t y u).2) x
  refine le_of_le_of_eq h ?_
  ring

/-- **Lemma `lem:bernsteinmatrix`, `α = (0,1)`**, quadratic form version. -/
theorem gform_dy_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (x y : ℝ) (u : Fin N → ℂ) :
    |gform (Matrix.of (dy (boxE d C) x y)) u| ≤ (d : ℝ) / 2 * W * nsq u := by
  rw [gform_of, qL_dy]
  obtain ⟨A, B, hAB⟩ := box_slice_snd d (fun m n => qc u (C m n)) x
  have h := deriv_abs_le_of_trig_range
    (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ))
    (fun p : ℤ × ℤ => p.2) A B (box_freq_snd d) (fun t => qL u (boxE d C x t))
    (fun t => (qL_boxE d C u x t).trans (hAB t)) (a * nsq u) ((a + W) * nsq u)
    (fun t => by rw [← gform_of]; exact (hW x t u).1)
    (fun t => by rw [← gform_of]; exact (hW x t u).2) y
  refine le_of_le_of_eq h ?_
  ring

/-! ## 4. Operator norm form -/

section OpNorm

/-- A symmetric operator whose quadratic form is bounded by `c ‖x‖²` has norm at most `c`. -/
theorem opNorm_le_of_symm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L[ℂ] V) (hT : (T : V →ₗ[ℂ] V).IsSymmetric) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : V, |RCLike.re ⟪T x, x⟫_ℂ| ≤ c * ‖x‖ ^ 2) : ‖T‖ ≤ c := by
  rw [T.norm_eq_iSup_rayleighQuotient hT]
  refine ciSup_le fun x => ?_
  show |T.reApplyInnerSelf x / ‖x‖ ^ 2| ≤ c
  rw [T.reApplyInnerSelf_apply, abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
  rcases eq_or_lt_of_le (sq_nonneg ‖x‖) with h0 | hpos
  · rw [← h0, div_zero]
    exact hc
  · rw [div_le_iff₀ hpos]
    exact h x

theorem re_inner_toEuclideanCLM (A : Mat N) (v : EuclideanSpace ℂ (Fin N)) :
    RCLike.re ⟪Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) A v, v⟫_ℂ
      = gform A (WithLp.ofLp v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
  unfold gform
  rw [Matrix.star_dotProduct (WithLp.ofLp v) (A *ᵥ WithLp.ofLp v),
    dotProduct_comm (star (A *ᵥ WithLp.ofLp v)) (WithLp.ofLp v)]
  exact (Complex.conj_re _).symm

theorem nsq_ofLp (v : EuclideanSpace ℂ (Fin N)) : nsq (WithLp.ofLp v) = ‖v‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

/-- If every `H(k)` is Hermitian, so is `∂ₓH(k)` (entrywise uniqueness of derivatives). -/
theorem isHermitian_dx (d : ℕ) (C : ℤ → ℤ → Ent N)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) (x y : ℝ) :
    (Matrix.of (dx (boxE d C) x y)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [Matrix.of_apply]
  have hD := hasDerivAt_boxE_fst d C x y
  unfold dx
  rw [hD.deriv]
  have h1 : HasDerivAt (fun t => boxE d C t y i j) (boxE d (cx C) x y i j) x :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hD i) j
  have h2 : HasDerivAt (fun t => star (boxE d C t y j i)) (star (boxE d (cx C) x y j i)) x :=
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hD j) i).star
  have hfun : (fun t => boxE d C t y i j) = fun t => star (boxE d C t y j i) := by
    funext t
    have := (hH t y).apply i j
    simp only [Matrix.of_apply] at this
    exact this.symm
  have h2' : HasDerivAt (fun t => boxE d C t y i j) (star (boxE d (cx C) x y j i)) x := by
    rw [hfun]
    exact h2
  exact h2'.unique h1

/-- If every `H(k)` is Hermitian, so is `∂ᵧH(k)`. -/
theorem isHermitian_dy (d : ℕ) (C : ℤ → ℤ → Ent N)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) (x y : ℝ) :
    (Matrix.of (dy (boxE d C) x y)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [Matrix.of_apply]
  have hD := hasDerivAt_boxE_snd d C x y
  unfold dy
  rw [hD.deriv]
  have h1 : HasDerivAt (fun t => boxE d C x t i j) (boxE d (cy C) x y i j) y :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hD i) j
  have h2 : HasDerivAt (fun t => star (boxE d C x t j i)) (star (boxE d (cy C) x y j i)) y :=
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hD j) i).star
  have hfun : (fun t => boxE d C x t i j) = fun t => star (boxE d C x t j i) := by
    funext t
    have := (hH x t).apply i j
    simp only [Matrix.of_apply] at this
    exact this.symm
  have h2' : HasDerivAt (fun t => boxE d C x t i j) (star (boxE d (cy C) x y j i)) y := by
    rw [hfun]
    exact h2
  exact h2'.unique h1

/-- **Lemma `lem:bernsteinmatrix`, `α = (1,0)`, operator norm** (main.tex line 687): for
Hermitian `H(k)` with spectrum in one fixed interval `[a, a + W]`, `‖∂ₓH(k)‖ ≤ d W / 2`. The
conclusion has exactly the shape of `hBx` of `BernsteinMatrix.trace_g_le_bernstein` with
`V = EuclideanSpace ℂ (Fin N)`, `dHx = toEuclideanCLM (∂ₓH(k))` and `d := (d : ℝ)`. The
hypothesis `0 ≤ W` is needed only for `N = 0`. -/
theorem opNorm_dx_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (dx (boxE d C) x y))‖
      ≤ (d : ℝ) * W / 2 := by
  refine opNorm_le_of_symm _ ?_ _ (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hW0) two_pos.le) ?_
  · exact Matrix.isSymmetric_toEuclideanLin_iff.2 (isHermitian_dx d C hH x y)
  · intro v
    rw [re_inner_toEuclideanCLM, ← nsq_ofLp]
    refine le_of_le_of_eq (gform_dx_abs_le d C a W hW x y _) ?_
    ring

/-- **Lemma `lem:bernsteinmatrix`, `α = (0,1)`, operator norm**: `‖∂ᵧH(k)‖ ≤ d W / 2`, the shape
of `hBy` of `BernsteinMatrix.trace_g_le_bernstein`. -/
theorem opNorm_dy_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (dy (boxE d C) x y))‖
      ≤ (d : ℝ) * W / 2 := by
  refine opNorm_le_of_symm _ ?_ _ (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hW0) two_pos.le) ?_
  · exact Matrix.isSymmetric_toEuclideanLin_iff.2 (isHermitian_dy d C hH x y)
  · intro v
    rw [re_inner_toEuclideanCLM, ← nsq_ofLp]
    refine le_of_le_of_eq (gform_dy_abs_le d C a W hW x y _) ?_
    ring

end OpNorm

/-! ## 5. Non-vacuity and sharpness of the matrix forms: `H = cos x` -/

theorem gform_dx_Ccos (x : ℝ) (u : Fin 1 → ℂ) :
    gform (Matrix.of (dx (boxE 1 Ccos) x 0)) u = -Real.sin x * nsq u := by
  rw [gform_of, qL_dx]
  have h : (fun t => qL u (boxE 1 Ccos t 0)) = fun t => Real.cos t * nsq u := by
    funext t
    rw [← gform_of, gform_Ccos]
  rw [h]
  exact ((Real.hasDerivAt_cos x).mul_const _).deriv

theorem Ccos_hermitian (x y : ℝ) : (Matrix.of (boxE 1 Ccos x y)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [boxE_Ccos]
  simp only [Matrix.of_apply]
  exact Complex.conj_ofReal _

/-- **Non-vacuity and sharpness** of `gform_dx_abs_le` (and non-vacuity of `gform_dy_abs_le`,
which has the same hypotheses): `H = cos x` (`d = 1`, `a = −1`, `W = 2`) satisfies `hW`, and at
`x = π/2`, `u = 1` the bound `(d/2) W ‖u‖² = 1` is attained. -/
theorem Ccos_dx_sharp :
    (∀ x y : ℝ, ∀ u : Fin 1 → ℂ, -1 * nsq u ≤ gform (Matrix.of (boxE 1 Ccos x y)) u ∧
      gform (Matrix.of (boxE 1 Ccos x y)) u ≤ (-1 + 2) * nsq u) ∧
    |gform (Matrix.of (dx (boxE 1 Ccos) (Real.pi / 2) 0)) (fun _ => 1)|
      = ((1 : ℕ) : ℝ) / 2 * 2 * nsq (fun _ : Fin 1 => (1 : ℂ)) := by
  refine ⟨Ccos_width, ?_⟩
  rw [gform_dx_Ccos, Real.sin_pi_div_two, nsq_one]
  simp

/-- **Non-vacuity and sharpness** of `opNorm_dx_le` (and non-vacuity of `opNorm_dy_le`, same
hypotheses): `H = cos x` satisfies `0 ≤ W`, `hW` and Hermiticity, and
`‖∂ₓH(π/2)‖ = 1 = d W / 2`. -/
theorem Ccos_opNorm_sharp :
    (0 : ℝ) ≤ 2 ∧
    (∀ x y : ℝ, ∀ u : Fin 1 → ℂ, -1 * nsq u ≤ gform (Matrix.of (boxE 1 Ccos x y)) u ∧
      gform (Matrix.of (boxE 1 Ccos x y)) u ≤ (-1 + 2) * nsq u) ∧
    (∀ x y : ℝ, (Matrix.of (boxE 1 Ccos x y)).IsHermitian) ∧
    ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) (Matrix.of (dx (boxE 1 Ccos) (Real.pi / 2) 0))‖
      = ((1 : ℕ) : ℝ) * 2 / 2 := by
  refine ⟨by norm_num, Ccos_width, Ccos_hermitian, le_antisymm ?_ ?_⟩
  · exact opNorm_dx_le 1 Ccos (-1) 2 (by norm_num) Ccos_width Ccos_hermitian _ _
  · obtain ⟨v, hv0⟩ : ∃ v : EuclideanSpace ℂ (Fin 1), WithLp.ofLp v = fun _ => (1 : ℂ) :=
      ⟨WithLp.toLp 2 (fun _ => (1 : ℂ)), rfl⟩
    have hr := (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ)
      (Matrix.of (dx (boxE 1 Ccos) (Real.pi / 2) 0))).rayleighQuotient_le_norm v
    have hv : ‖v‖ ^ 2 = 1 := by
      rw [← nsq_ofLp, hv0, nsq_one]
      simp
    have hq : (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ)
        (Matrix.of (dx (boxE 1 Ccos) (Real.pi / 2) 0))).rayleighQuotient v = -1 := by
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        re_inner_toEuclideanCLM, hv, div_one, gform_dx_Ccos, Real.sin_pi_div_two, nsq_ofLp, hv]
      ring
    rw [hq] at hr
    have e : ((1 : ℕ) : ℝ) * 2 / 2 = |(-1 : ℝ)| := by norm_num
    rw [e]
    exact hr

end

end Qgeo.BernsteinFirst

#print axioms Qgeo.BernsteinFirst.deriv_abs_le_of_trig_range
#print axioms Qgeo.BernsteinFirst.bernstein_first_deriv_le_range
#print axioms Qgeo.BernsteinFirst.first_sharp
#print axioms Qgeo.BernsteinFirst.first_sharp_general
#print axioms Qgeo.BernsteinFirst.gform_dx_abs_le
#print axioms Qgeo.BernsteinFirst.gform_dy_abs_le
#print axioms Qgeo.BernsteinFirst.opNorm_dx_le
#print axioms Qgeo.BernsteinFirst.opNorm_dy_le
#print axioms Qgeo.BernsteinFirst.Ccos_dx_sharp
#print axioms Qgeo.BernsteinFirst.Ccos_opNorm_sharp
