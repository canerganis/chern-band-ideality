import Mathlib

/-!
# The Bernstein step: second derivative of a bounded nonnegative trigonometric polynomial

Paper reference: `qgeo/proof_unconditional.md`, Theorem U, Step 3 ("The Bernstein step above is
the statement `a ≤ d²/2`"), and the value `a*(box of range d) = d²/2` quoted after the definition
of `a*(S)` in Section 5b. Feasibility note: item C in `qgeo/lean_fizibilite.md`.

## What is proved

* `second_deriv_le_of_trig` (general form). Let
  `φ t = ∑ i ∈ s, (A i * cos (ω i * t) + B i * sin (ω i * t))` with integer frequencies
  `|ω i| ≤ d`, and `0 ≤ φ t ≤ 1` for all real `t`. Then `deriv (deriv φ) t₀ ≤ d² / 2` at every
  point `t₀`. The second derivative is Mathlib's `deriv` applied twice.
* `bernstein_second_deriv_le` (one variable, the form asked for). For
  `φ t = ∑ k ∈ range (d + 1), (a k * cos (k * t) + b k * sin (k * t))` with `0 ≤ φ ≤ 1` and
  `φ 0 = 0`: `deriv (deriv φ) 0 ≤ d² / 2`. The polynomial need not be even.
* `bernstein_sharp` (the constant is attained in one variable). `φ t = (1 - cos (d * t)) / 2` has
  the form above with explicit coefficients `extremalCoeff d`, takes values in `[0, 1]`, vanishes
  at `0`, and has `deriv (deriv φ) 0 = d² / 2`.
* `box_second_partials_le`, `box_bernstein`, `box_isotropic_le` (two variables, Fourier support in
  the box). For
  `f x y = ∑ m ∈ Icc (-d) d, ∑ n ∈ Icc (-d) d, Re (c m n * exp (i (m x + n y)))` with
  `0 ≤ f ≤ 1`, both pure second partial derivatives at any point are at most `d² / 2`. If both are
  equal to `a` at a zero of `f`, then `a ≤ d² / 2`.
* `boxExtremal_spec` (the two variable extremal function). `boxExtremal d x y = (1 - T_d(c)) / 2`
  with `c = (1 + cos x)(1 + cos y) / 2 - 1` has values in `[0, 1]`, vanishes at the origin, and
  has Hessian `(d² / 2) • 1` at the origin. The Hessian is stated entry by entry with iterated
  `deriv`: both pure second partials equal `d² / 2`, both mixed second partials equal `0`.
* `second_deriv_le_of_trig_range`, `bernstein_second_deriv_le_range` (range form, one variable).
  If `m ≤ ψ ≤ M` everywhere, then `deriv (deriv ψ) t₀ ≤ d² / 2 * (M - m)` at every point `t₀`.
  This is the line of Step 3 of Theorem U, `∂_x² φ ≤ (d² / 2) (max φ - min φ)`, for any lower
  bound `m` and upper bound `M`. No assumption `m < M`: for `m = M` the function is constant.
* `box_second_partials_le_range` (range form, two variables, Fourier support in the box). If
  `lo ≤ f ≤ hi` everywhere, both pure second partial derivatives at any point are at most
  `d² / 2 * (hi - lo)`. `box_second_partial_fst_le_range` and `box_second_partial_snd_le_range`
  are the same for one variable at a time, with bounds only along the line that is used.

## Remark on the vanishing hypothesis

The hypotheses `φ 0 = 0` and `f x₀ y₀ = 0` are not used in the proofs. The bound on the second
derivative holds at every point as soon as `0 ≤ φ ≤ 1`. They are kept (with an underscore name) in
`bernstein_second_deriv_le`, `box_bernstein` and `box_isotropic_le` so that these read like the
statement in the paper. The versions without them are `second_deriv_le_of_trig`,
`bernstein_second_deriv_le_at` and `box_second_partials_le`.

## Proof

Fix `t₀`. The even part `θ ↦ (φ (t₀ + θ) + φ (t₀ - θ)) / 2` equals `Q (cos θ)` for the real
polynomial `Q = ∑ a' i • T_{ω i}` (Chebyshev polynomials), `a' i = A i cos (ω i t₀) + B i sin (ω i t₀)`,
of degree at most `d`. Then `P = 1 - 2 Q` has `|P| ≤ 1` on `[-1, 1]`, and Mathlib's
`Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one` (first derivative, at the
point `1`) gives `P'(1) ≤ T_d'(1) = d²`. Finally `P'(1) = -2 ∑ a' i (ω i)² = 2 φ''(t₀)`.
For the range form with `m < M` the same argument is run with `P = (M + m) r - 2 r Q`,
`r = (M - m)⁻¹`.

## What is not proved here

* This is not the band statement (Theorem U or U′ of the paper). Only the Bernstein step is
  formalised: from a profile `f` with `0 ≤ f ≤ 1` to the bound `d² / 2` on its curvature, and
  from a function with `m ≤ ψ ≤ M` to the bound `d² / 2 * (M - m)`.
* The maximum and the minimum of `ψ` or `f` are not constructed. The range theorems take any
  lower bound and any upper bound as hypotheses. The line of the paper is the case where these
  are the minimum and the maximum.
* That the two variable extremal function `boxExtremal d` has Fourier support in the box
  `[-d, d]²` is not proved here. It is true (`T_d(c)` has degree `d` in `c`, and `c` has
  frequencies in `{-1, 0, 1}²`), but without it `boxExtremal_spec` does not yet show that the
  function is admissible in the definition of `a*`. So the lower bound `a*(box) ≥ d² / 2` is not
  formalised, only the upper bound `a ≤ d² / 2` (`box_isotropic_le`), the one variable sharpness
  (`bernstein_sharp`) and the listed properties of the two variable function.
* The existence of the maximum in the definition of `a*(S)` is not addressed.
-/

namespace Qgeo.Bernstein

open Polynomial

/-! ### Trigonometric sums with integer frequencies -/

/-- A real trigonometric sum over a finite index set `s`. The term `i` has integer frequency
`ω i`, cosine coefficient `A i` and sine coefficient `B i`. -/
noncomputable def trigSum {ι : Type*} (s : Finset ι) (ω : ι → ℤ) (A B : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t) + B i * Real.sin ((ω i : ℝ) * t))

/-- The derivative of a trigonometric sum is the trigonometric sum with coefficients
`(B i * ω i, -(A i * ω i))`. -/
theorem hasDerivAt_trigSum {ι : Type*} (s : Finset ι) (ω : ι → ℤ) (A B : ι → ℝ) (t : ℝ) :
    HasDerivAt (trigSum s ω A B)
      (trigSum s ω (fun i => B i * (ω i : ℝ)) (fun i => -(A i * (ω i : ℝ))) t) t := by
  have h : HasDerivAt
      (fun u : ℝ => ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * u) + B i * Real.sin ((ω i : ℝ) * u)))
      (∑ i ∈ s, (A i * (-Real.sin ((ω i : ℝ) * t) * (ω i : ℝ))
        + B i * (Real.cos ((ω i : ℝ) * t) * (ω i : ℝ)))) t := by
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    have hlin : HasDerivAt (fun u : ℝ => (ω i : ℝ) * u) (ω i : ℝ) t :=
      hasDerivAt_const_mul (ω i : ℝ)
    exact (hlin.cos.const_mul (A i)).fun_add (hlin.sin.const_mul (B i))
  have hval : (∑ i ∈ s, (A i * (-Real.sin ((ω i : ℝ) * t) * (ω i : ℝ))
        + B i * (Real.cos ((ω i : ℝ) * t) * (ω i : ℝ))))
      = trigSum s ω (fun i => B i * (ω i : ℝ)) (fun i => -(A i * (ω i : ℝ))) t := by
    show _ = ∑ i ∈ s, ((B i * (ω i : ℝ)) * Real.cos ((ω i : ℝ) * t)
        + (-(A i * (ω i : ℝ))) * Real.sin ((ω i : ℝ) * t))
    exact Finset.sum_congr rfl (fun i _ => by ring)
  exact h.congr_deriv hval

/-- The second derivative of a trigonometric sum, at any point. -/
theorem deriv_deriv_trigSum {ι : Type*} (s : Finset ι) (ω : ι → ℤ) (A B : ι → ℝ) (t₀ : ℝ) :
    deriv (deriv (trigSum s ω A B)) t₀ =
      -∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀))
        * (ω i : ℝ) ^ 2 := by
  have h1 : deriv (trigSum s ω A B)
      = trigSum s ω (fun i => B i * (ω i : ℝ)) (fun i => -(A i * (ω i : ℝ))) :=
    funext fun t => (hasDerivAt_trigSum s ω A B t).deriv
  have h2 : deriv (trigSum s ω (fun i => B i * (ω i : ℝ)) (fun i => -(A i * (ω i : ℝ)))) t₀
      = ∑ i ∈ s, ((-(A i * (ω i : ℝ)) * (ω i : ℝ)) * Real.cos ((ω i : ℝ) * t₀)
          + (-(B i * (ω i : ℝ) * (ω i : ℝ))) * Real.sin ((ω i : ℝ) * t₀)) :=
    (hasDerivAt_trigSum s ω (fun i => B i * (ω i : ℝ)) (fun i => -(A i * (ω i : ℝ))) t₀).deriv
  rw [h1, h2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Addition formulas for one term: the sum of the values at `u + v` and `u - v`. -/
theorem trig_pair (A B w u v : ℝ) :
    (A * Real.cos (w * (u + v)) + B * Real.sin (w * (u + v)))
      + (A * Real.cos (w * (u - v)) + B * Real.sin (w * (u - v)))
      = 2 * ((A * Real.cos (w * u) + B * Real.sin (w * u)) * Real.cos (w * v)) := by
  rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ring

/-- Twice the even part of a trigonometric sum around `t₀` is a cosine sum. -/
theorem trigSum_add_sub {ι : Type*} (s : Finset ι) (ω : ι → ℤ) (A B : ι → ℝ) (t₀ θ : ℝ) :
    trigSum s ω A B (t₀ + θ) + trigSum s ω A B (t₀ - θ)
      = 2 * ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀))
          * Real.cos ((ω i : ℝ) * θ) := by
  show (∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * (t₀ + θ)) + B i * Real.sin ((ω i : ℝ) * (t₀ + θ))))
      + (∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * (t₀ - θ)) + B i * Real.sin ((ω i : ℝ) * (t₀ - θ))))
      = 2 * ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀))
          * Real.cos ((ω i : ℝ) * θ)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => trig_pair (A i) (B i) (ω i : ℝ) t₀ θ)

/-! ### The Chebyshev side -/

/-- The real polynomial `∑ i ∈ s, a i • T_{ω i}`, a combination of Chebyshev polynomials of the
first kind. -/
noncomputable def chebSum {ι : Type*} (s : Finset ι) (ω : ι → ℤ) (a : ι → ℝ) : ℝ[X] :=
  ∑ i ∈ s, C (a i) * Polynomial.Chebyshev.T ℝ (ω i)

theorem chebSum_eval_cos {ι : Type*} (s : Finset ι) (ω : ι → ℤ) (a : ι → ℝ) (θ : ℝ) :
    (chebSum s ω a).eval (Real.cos θ) = ∑ i ∈ s, a i * Real.cos ((ω i : ℝ) * θ) := by
  unfold chebSum
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [eval_C_mul, Polynomial.Chebyshev.T_real_cos]

theorem chebSum_natDegree_le {ι : Type*} {d : ℕ} (s : Finset ι) (ω : ι → ℤ) (a : ι → ℝ)
    (hω : ∀ i ∈ s, (ω i).natAbs ≤ d) : (chebSum s ω a).natDegree ≤ d := by
  unfold chebSum
  refine natDegree_sum_le_of_forall_le s _ (fun i hi => ?_)
  have h1 : (C (a i) * Polynomial.Chebyshev.T ℝ (ω i)).natDegree
      ≤ (Polynomial.Chebyshev.T ℝ (ω i)).natDegree := natDegree_C_mul_le (a i) _
  have h2 : (Polynomial.Chebyshev.T ℝ (ω i)).natDegree = (ω i).natAbs :=
    Polynomial.Chebyshev.natDegree_T ℝ (ω i)
  exact le_trans h1 (le_trans (le_of_eq h2) (hω i hi))

theorem chebSum_derivative_eval_one {ι : Type*} (s : Finset ι) (ω : ι → ℤ) (a : ι → ℝ) :
    (derivative (chebSum s ω a)).eval 1 = ∑ i ∈ s, a i * (ω i : ℝ) ^ 2 := by
  unfold chebSum
  rw [derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hT : (derivative (Polynomial.Chebyshev.T ℝ (ω i))).eval 1 = (ω i : ℝ) ^ 2 := by
    exact_mod_cast Polynomial.Chebyshev.derivative_T_eval_one (R := ℝ) (ω i)
  rw [derivative_C_mul, eval_C_mul, hT]

/-- The even case, in Chebyshev form. If `θ ↦ ∑ a i * cos (ω i * θ)` has values in `[0, 1]` and
all frequencies have absolute value at most `d`, then `-2 ∑ a i (ω i)² ≤ d²`. This is where
Mathlib's extremal property of Chebyshev polynomials is used. -/
theorem chebSum_bound {ι : Type*} {d : ℕ} (s : Finset ι) (ω : ι → ℤ) (a : ι → ℝ)
    (hω : ∀ i ∈ s, (ω i).natAbs ≤ d)
    (h : ∀ θ : ℝ, 0 ≤ ∑ i ∈ s, a i * Real.cos ((ω i : ℝ) * θ) ∧
      ∑ i ∈ s, a i * Real.cos ((ω i : ℝ) * θ) ≤ 1) :
    -(2 * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2) ≤ (d : ℝ) ^ 2 := by
  have hdegQ : (chebSum s ω a).natDegree ≤ d := chebSum_natDegree_le s ω a hω
  have hnatP : (C (1 : ℝ) - C (2 : ℝ) * chebSum s ω a).natDegree ≤ d := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [natDegree_C]
      exact Nat.zero_le d
    · exact le_trans (natDegree_C_mul_le _ _) hdegQ
  have hdegP := natDegree_le_iff_degree_le.mp hnatP
  have hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(C (1 : ℝ) - C (2 : ℝ) * chebSum s ω a).eval x| ≤ 1 := by
    intro x hx
    have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
    have hev : (chebSum s ω a).eval x
        = ∑ i ∈ s, a i * Real.cos ((ω i : ℝ) * Real.arccos x) := by
      have h' := chebSum_eval_cos s ω a (Real.arccos x)
      rw [hcos] at h'
      exact h'
    have hb := h (Real.arccos x)
    have hval : (C (1 : ℝ) - C (2 : ℝ) * chebSum s ω a).eval x
        = 1 - 2 * ∑ i ∈ s, a i * Real.cos ((ω i : ℝ) * Real.arccos x) := by
      rw [eval_sub, eval_C, eval_C_mul, hev]
    rw [hval, abs_le]
    constructor
    · linarith [hb.2]
    · linarith [hb.1]
  have key := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n := d) (P := C (1 : ℝ) - C (2 : ℝ) * chebSum s ω a) (k := 1) (x := (1 : ℝ))
    (le_refl (1 : ℝ)) hdegP hbnd
  have key' : (derivative (C (1 : ℝ) - C (2 : ℝ) * chebSum s ω a)).eval 1
      ≤ (derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval 1 := key
  have hL : (derivative (C (1 : ℝ) - C (2 : ℝ) * chebSum s ω a)).eval 1
      = -(2 * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2) := by
    rw [derivative_sub, derivative_C, zero_sub, eval_neg, derivative_C_mul, eval_C_mul,
      chebSum_derivative_eval_one]
  have hR : (derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval 1 = (d : ℝ) ^ 2 := by
    exact_mod_cast Polynomial.Chebyshev.derivative_T_eval_one (R := ℝ) (d : ℤ)
  calc -(2 * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2)
      = (derivative (C (1 : ℝ) - C (2 : ℝ) * chebSum s ω a)).eval 1 := hL.symm
    _ ≤ (derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval 1 := key'
    _ = (d : ℝ) ^ 2 := hR

/-! ### The general one variable bound -/

/-- The bound for `trigSum`, at any point `t₀`. -/
theorem trigSum_second_deriv_le {ι : Type*} {d : ℕ} (s : Finset ι) (ω : ι → ℤ) (A B : ι → ℝ)
    (hω : ∀ i ∈ s, (ω i).natAbs ≤ d)
    (hnonneg : ∀ t : ℝ, 0 ≤ trigSum s ω A B t) (hle : ∀ t : ℝ, trigSum s ω A B t ≤ 1)
    (t₀ : ℝ) :
    deriv (deriv (trigSum s ω A B)) t₀ ≤ (d : ℝ) ^ 2 / 2 := by
  have heven : ∀ θ : ℝ,
      0 ≤ ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀))
          * Real.cos ((ω i : ℝ) * θ) ∧
      ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀))
          * Real.cos ((ω i : ℝ) * θ) ≤ 1 := by
    intro θ
    have h := trigSum_add_sub s ω A B t₀ θ
    have h1 := hnonneg (t₀ + θ)
    have h2 := hnonneg (t₀ - θ)
    have h3 := hle (t₀ + θ)
    have h4 := hle (t₀ - θ)
    constructor
    · linarith
    · linarith
  have key : -(2 * ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀))
      * (ω i : ℝ) ^ 2) ≤ (d : ℝ) ^ 2 :=
    chebSum_bound s ω
      (fun i => A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀)) hω heven
  have h2 := deriv_deriv_trigSum s ω A B t₀
  rw [h2]
  linarith

/-- **Bernstein step, general form.** A real trigonometric polynomial with integer frequencies of
absolute value at most `d` and with values in `[0, 1]` has second derivative at most `d² / 2` at
every point. -/
theorem second_deriv_le_of_trig {ι : Type*} {d : ℕ} (s : Finset ι) (ω : ι → ℤ) (A B : ι → ℝ)
    (hω : ∀ i ∈ s, (ω i).natAbs ≤ d) (φ : ℝ → ℝ)
    (hφ : ∀ t : ℝ, φ t
      = ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t) + B i * Real.sin ((ω i : ℝ) * t)))
    (hnonneg : ∀ t : ℝ, 0 ≤ φ t) (hle : ∀ t : ℝ, φ t ≤ 1) (t₀ : ℝ) :
    deriv (deriv φ) t₀ ≤ (d : ℝ) ^ 2 / 2 := by
  have hφeq : φ = trigSum s ω A B := funext hφ
  subst hφeq
  exact trigSum_second_deriv_le s ω A B hω hnonneg hle t₀

/-! ### Statement 1: one variable, frequencies `0, 1, ..., d` -/

/-- One variable, at an arbitrary point `t₀` and without a vanishing hypothesis. -/
theorem bernstein_second_deriv_le_at (d : ℕ) (a b : ℕ → ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ t : ℝ, φ t
      = ∑ k ∈ Finset.range (d + 1), (a k * Real.cos (k * t) + b k * Real.sin (k * t)))
    (hnonneg : ∀ t : ℝ, 0 ≤ φ t) (hle : ∀ t : ℝ, φ t ≤ 1) (t₀ : ℝ) :
    deriv (deriv φ) t₀ ≤ (d : ℝ) ^ 2 / 2 := by
  refine second_deriv_le_of_trig (Finset.range (d + 1)) (fun k : ℕ => (k : ℤ)) a b ?_ φ ?_
    hnonneg hle t₀
  · intro k hk
    have hk' : k < d + 1 := Finset.mem_range.mp hk
    show ((k : ℕ) : ℤ).natAbs ≤ d
    omega
  · intro t
    rw [hφ t]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    show a k * Real.cos ((k : ℝ) * t) + b k * Real.sin ((k : ℝ) * t)
      = a k * Real.cos ((((k : ℕ) : ℤ) : ℝ) * t) + b k * Real.sin ((((k : ℕ) : ℤ) : ℝ) * t)
    rw [Int.cast_natCast]

/-- **Bernstein step, one variable.** A real trigonometric polynomial `φ` of degree at most `d`
(not necessarily even) with `0 ≤ φ ≤ 1` and `φ 0 = 0` has `φ''(0) ≤ d² / 2`.
The hypothesis `φ 0 = 0` is not used, see `bernstein_second_deriv_le_at`. -/
theorem bernstein_second_deriv_le (d : ℕ) (a b : ℕ → ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ t : ℝ, φ t
      = ∑ k ∈ Finset.range (d + 1), (a k * Real.cos (k * t) + b k * Real.sin (k * t)))
    (hnonneg : ∀ t : ℝ, 0 ≤ φ t) (hle : ∀ t : ℝ, φ t ≤ 1) (_hzero : φ 0 = 0) :
    deriv (deriv φ) 0 ≤ (d : ℝ) ^ 2 / 2 :=
  bernstein_second_deriv_le_at d a b φ hφ hnonneg hle 0

/-! ### Statement 2: the constant `d² / 2` is attained in one variable -/

/-- Coefficients of the extremal polynomial `(1 - cos (d t)) / 2`: `1/2` at frequency `0` and
`-1/2` at frequency `d`. For `d = 0` the two cancel. -/
noncomputable def extremalCoeff (d k : ℕ) : ℝ :=
  (if k = 0 then (1 / 2 : ℝ) else 0) - (if k = d then (1 / 2 : ℝ) else 0)

/-- `(1 - cos (d t)) / 2` is a trigonometric polynomial of degree at most `d`, with explicit
coefficients. -/
theorem extremal_eq_sum (d : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (d + 1),
        (extremalCoeff d k * Real.cos (k * t) + (0 : ℝ) * Real.sin (k * t))
      = (1 - Real.cos ((d : ℝ) * t)) / 2 := by
  have h0 : (0 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hd : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have h1 : ∑ k ∈ Finset.range (d + 1), (if k = 0 then (1 / 2 : ℝ) else 0) * Real.cos (k * t)
      = 1 / 2 := by
    rw [Finset.sum_eq_single_of_mem 0 h0]
    · simp
    · intro j _ hj
      simp [hj]
  have h2 : ∑ k ∈ Finset.range (d + 1), (if k = d then (1 / 2 : ℝ) else 0) * Real.cos (k * t)
      = 1 / 2 * Real.cos ((d : ℝ) * t) := by
    rw [Finset.sum_eq_single_of_mem d hd]
    · simp
    · intro j _ hj
      simp [hj]
  have hsplit : ∑ k ∈ Finset.range (d + 1),
        (extremalCoeff d k * Real.cos (k * t) + (0 : ℝ) * Real.sin (k * t))
      = (∑ k ∈ Finset.range (d + 1), (if k = 0 then (1 / 2 : ℝ) else 0) * Real.cos (k * t))
        - ∑ k ∈ Finset.range (d + 1), (if k = d then (1 / 2 : ℝ) else 0) * Real.cos (k * t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold extremalCoeff
    ring
  rw [hsplit, h1, h2]
  ring

theorem extremal_bounds (d : ℕ) (t : ℝ) :
    0 ≤ (1 - Real.cos ((d : ℝ) * t)) / 2 ∧ (1 - Real.cos ((d : ℝ) * t)) / 2 ≤ 1 := by
  have h1 := Real.neg_one_le_cos ((d : ℝ) * t)
  have h2 := Real.cos_le_one ((d : ℝ) * t)
  constructor
  · linarith
  · linarith

theorem extremal_zero (d : ℕ) : (1 - Real.cos ((d : ℝ) * 0)) / 2 = 0 := by
  rw [mul_zero, Real.cos_zero]
  norm_num

theorem extremal_second_deriv (d : ℕ) :
    deriv (deriv (fun t : ℝ => (1 - Real.cos ((d : ℝ) * t)) / 2)) 0 = (d : ℝ) ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (1 - Real.cos ((d : ℝ) * u)) / 2)
      ((d : ℝ) * Real.sin ((d : ℝ) * t) / 2) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ => (d : ℝ) * u) (d : ℝ) t := hasDerivAt_const_mul (d : ℝ)
    have h := (hlin.cos.const_sub 1).div_const 2
    exact h.congr_deriv (by ring)
  have hd1 : deriv (fun t : ℝ => (1 - Real.cos ((d : ℝ) * t)) / 2)
      = fun t : ℝ => (d : ℝ) * Real.sin ((d : ℝ) * t) / 2 :=
    funext fun t => (h1 t).deriv
  have h2 : HasDerivAt (fun t : ℝ => (d : ℝ) * Real.sin ((d : ℝ) * t) / 2)
      ((d : ℝ) * (Real.cos ((d : ℝ) * 0) * (d : ℝ)) / 2) 0 := by
    have hlin : HasDerivAt (fun u : ℝ => (d : ℝ) * u) (d : ℝ) 0 := hasDerivAt_const_mul (d : ℝ)
    exact (hlin.sin.const_mul (d : ℝ)).div_const 2
  rw [hd1, h2.deriv, mul_zero, Real.cos_zero]
  ring

/-- **Sharpness in one variable.** The function `φ t = (1 - cos (d t)) / 2` satisfies all
hypotheses of `bernstein_second_deriv_le` and has `φ''(0) = d² / 2`. -/
theorem bernstein_sharp (d : ℕ) :
    ∃ a b : ℕ → ℝ, ∃ φ : ℝ → ℝ,
      (∀ t : ℝ, φ t
        = ∑ k ∈ Finset.range (d + 1), (a k * Real.cos (k * t) + b k * Real.sin (k * t))) ∧
      (∀ t : ℝ, φ t = (1 - Real.cos ((d : ℝ) * t)) / 2) ∧
      (∀ t : ℝ, 0 ≤ φ t) ∧ (∀ t : ℝ, φ t ≤ 1) ∧ φ 0 = 0 ∧
      deriv (deriv φ) 0 = (d : ℝ) ^ 2 / 2 := by
  refine ⟨extremalCoeff d, fun _ => 0, fun t : ℝ => (1 - Real.cos ((d : ℝ) * t)) / 2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (extremal_eq_sum d t).symm
  · intro t
    rfl
  · intro t
    exact (extremal_bounds d t).1
  · intro t
    exact (extremal_bounds d t).2
  · exact extremal_zero d
  · exact extremal_second_deriv d

/-! ### Statement 3: two variables, Fourier support in the box `[-d, d]²` -/

/-- Real part of `w * exp (i θ)` for real `θ`. -/
theorem re_mul_exp (w : ℂ) (θ : ℝ) :
    (w * Complex.exp (Complex.I * (θ : ℂ))).re = w.re * Real.cos θ - w.im * Real.sin θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- One Fourier mode, written as a trigonometric monomial in the first variable. -/
theorem box_term_fst (w : ℂ) (m n : ℤ) (x y : ℝ) :
    (w * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re
      = (w.re * Real.cos ((n : ℝ) * y) - w.im * Real.sin ((n : ℝ) * y)) * Real.cos ((m : ℝ) * x)
        + (-(w.re * Real.sin ((n : ℝ) * y)) - w.im * Real.cos ((n : ℝ) * y))
          * Real.sin ((m : ℝ) * x) := by
  have harg : ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))
      = (((m : ℝ) * x + (n : ℝ) * y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, re_mul_exp, Real.cos_add, Real.sin_add]
  ring

/-- One Fourier mode, written as a trigonometric monomial in the second variable. -/
theorem box_term_snd (w : ℂ) (m n : ℤ) (x y : ℝ) :
    (w * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re
      = (w.re * Real.cos ((m : ℝ) * x) - w.im * Real.sin ((m : ℝ) * x)) * Real.cos ((n : ℝ) * y)
        + (-(w.re * Real.sin ((m : ℝ) * x)) - w.im * Real.cos ((m : ℝ) * x))
          * Real.sin ((n : ℝ) * y) := by
  rw [box_term_fst]
  ring

/-- For fixed `y₀`, the function `x ↦ f x y₀` is a trigonometric sum indexed by the box, with
frequency `p.1` at the index `p`. -/
theorem box_slice_fst (d : ℕ) (c : ℤ → ℤ → ℂ) (y₀ : ℝ) :
    ∃ A B : ℤ × ℤ → ℝ, ∀ x : ℝ,
      (∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y₀ : ℂ)))).re)
      = ∑ p ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (A p * Real.cos ((p.1 : ℝ) * x) + B p * Real.sin ((p.1 : ℝ) * x)) := by
  refine ⟨fun p => (c p.1 p.2).re * Real.cos ((p.2 : ℝ) * y₀)
      - (c p.1 p.2).im * Real.sin ((p.2 : ℝ) * y₀),
    fun p => -((c p.1 p.2).re * Real.sin ((p.2 : ℝ) * y₀))
      - (c p.1 p.2).im * Real.cos ((p.2 : ℝ) * y₀), ?_⟩
  intro x
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
  exact box_term_fst (c m n) m n x y₀

/-- For fixed `x₀`, the function `y ↦ f x₀ y` is a trigonometric sum indexed by the box, with
frequency `p.2` at the index `p`. -/
theorem box_slice_snd (d : ℕ) (c : ℤ → ℤ → ℂ) (x₀ : ℝ) :
    ∃ A B : ℤ × ℤ → ℝ, ∀ y : ℝ,
      (∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x₀ : ℂ) + (n : ℂ) * (y : ℂ)))).re)
      = ∑ p ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (A p * Real.cos ((p.2 : ℝ) * y) + B p * Real.sin ((p.2 : ℝ) * y)) := by
  refine ⟨fun p => (c p.1 p.2).re * Real.cos ((p.1 : ℝ) * x₀)
      - (c p.1 p.2).im * Real.sin ((p.1 : ℝ) * x₀),
    fun p => -((c p.1 p.2).re * Real.sin ((p.1 : ℝ) * x₀))
      - (c p.1 p.2).im * Real.cos ((p.1 : ℝ) * x₀), ?_⟩
  intro y
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
  exact box_term_snd (c m n) m n x₀ y

theorem box_freq_fst (d : ℕ) :
    ∀ p ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ),
      (p.1).natAbs ≤ d := by
  intro p hp
  have h := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
  omega

theorem box_freq_snd (d : ℕ) :
    ∀ p ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ),
      (p.2).natAbs ≤ d := by
  intro p hp
  have h := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
  omega

/-- Two variables, at an arbitrary point and without a vanishing hypothesis: both pure second
partial derivatives are at most `d² / 2`. -/
theorem box_second_partials_le (d : ℕ) (c : ℤ → ℤ → ℂ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ x y : ℝ, f x y
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re)
    (hnonneg : ∀ x y : ℝ, 0 ≤ f x y) (hle : ∀ x y : ℝ, f x y ≤ 1) (x₀ y₀ : ℝ) :
    deriv (deriv (fun x : ℝ => f x y₀)) x₀ ≤ (d : ℝ) ^ 2 / 2 ∧
    deriv (deriv (fun y : ℝ => f x₀ y)) y₀ ≤ (d : ℝ) ^ 2 / 2 := by
  constructor
  · obtain ⟨A, B, hAB⟩ := box_slice_fst d c y₀
    exact second_deriv_le_of_trig
      (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ))
      (fun p : ℤ × ℤ => p.1) A B (box_freq_fst d) (fun x : ℝ => f x y₀)
      (fun x => (hf x y₀).trans (hAB x)) (fun x => hnonneg x y₀) (fun x => hle x y₀) x₀
  · obtain ⟨A, B, hAB⟩ := box_slice_snd d c x₀
    exact second_deriv_le_of_trig
      (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ))
      (fun p : ℤ × ℤ => p.2) A B (box_freq_snd d) (fun y : ℝ => f x₀ y)
      (fun y => (hf x₀ y).trans (hAB y)) (fun y => hnonneg x₀ y) (fun y => hle x₀ y) y₀

/-- **Bernstein step, two variables.** A real function `f` with Fourier support in the box
`[-d, d]²`, `0 ≤ f ≤ 1` and `f x₀ y₀ = 0` has both pure second partial derivatives at `(x₀, y₀)`
at most `d² / 2`. The hypothesis `f x₀ y₀ = 0` is not used, see `box_second_partials_le`. -/
theorem box_bernstein (d : ℕ) (c : ℤ → ℤ → ℂ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ x y : ℝ, f x y
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re)
    (hnonneg : ∀ x y : ℝ, 0 ≤ f x y) (hle : ∀ x y : ℝ, f x y ≤ 1) (x₀ y₀ : ℝ)
    (_hzero : f x₀ y₀ = 0) :
    deriv (deriv (fun x : ℝ => f x y₀)) x₀ ≤ (d : ℝ) ^ 2 / 2 ∧
    deriv (deriv (fun y : ℝ => f x₀ y)) y₀ ≤ (d : ℝ) ^ 2 / 2 :=
  box_second_partials_le d c f hf hnonneg hle x₀ y₀

/-- **The statement `a ≤ d² / 2` of the paper.** If `f` has Fourier support in the box `[-d, d]²`,
`0 ≤ f ≤ 1`, `f x₀ y₀ = 0`, and both pure second partial derivatives at `(x₀, y₀)` are equal to
`a` (as they are when the Hessian is `a • 1`), then `a ≤ d² / 2`. -/
theorem box_isotropic_le (d : ℕ) (c : ℤ → ℤ → ℂ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ x y : ℝ, f x y
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re)
    (hnonneg : ∀ x y : ℝ, 0 ≤ f x y) (hle : ∀ x y : ℝ, f x y ≤ 1) (x₀ y₀ : ℝ)
    (_hzero : f x₀ y₀ = 0) (a : ℝ)
    (hxx : deriv (deriv (fun x : ℝ => f x y₀)) x₀ = a)
    (_hyy : deriv (deriv (fun y : ℝ => f x₀ y)) y₀ = a) :
    a ≤ (d : ℝ) ^ 2 / 2 := by
  have h := (box_second_partials_le d c f hf hnonneg hle x₀ y₀).1
  calc a = deriv (deriv (fun x : ℝ => f x y₀)) x₀ := hxx.symm
    _ ≤ (d : ℝ) ^ 2 / 2 := h

/-! ### Statement 4: the two variable extremal function -/

/-- The inner function `c(x, y) = (1 + cos x)(1 + cos y) / 2 - 1`. -/
noncomputable def boxCore (x y : ℝ) : ℝ :=
  (1 + Real.cos x) * (1 + Real.cos y) / 2 - 1

/-- The two variable extremal function `(1 - T_d(c(x, y))) / 2`, with `T_d` the Chebyshev
polynomial of the first kind. -/
noncomputable def boxExtremal (d : ℕ) (x y : ℝ) : ℝ :=
  (1 - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (boxCore x y)) / 2

theorem boxCore_mem_Icc (x y : ℝ) : boxCore x y ∈ Set.Icc (-1 : ℝ) 1 := by
  have hx1 := Real.neg_one_le_cos x
  have hx2 := Real.cos_le_one x
  have hy1 := Real.neg_one_le_cos y
  have hy2 := Real.cos_le_one y
  have h1 : 0 ≤ (1 + Real.cos x) * (1 + Real.cos y) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - Real.cos x) * (1 + Real.cos y) :=
    mul_nonneg (by linarith) (by linarith)
  refine Set.mem_Icc.mpr ⟨?_, ?_⟩
  · unfold boxCore
    linarith
  · unfold boxCore
    linarith

theorem boxExtremal_bounds (d : ℕ) (x y : ℝ) :
    0 ≤ boxExtremal d x y ∧ boxExtremal d x y ≤ 1 := by
  have h := Set.mem_Icc.mp
    (Polynomial.Chebyshev.eval_T_real_mem_Icc (d : ℤ) (boxCore_mem_Icc x y))
  unfold boxExtremal
  constructor
  · linarith [h.2]
  · linarith [h.1]

theorem boxCore_zero : boxCore 0 0 = 1 := by
  unfold boxCore
  rw [Real.cos_zero]
  norm_num

theorem boxExtremal_zero (d : ℕ) : boxExtremal d 0 0 = 0 := by
  unfold boxExtremal
  rw [boxCore_zero, Polynomial.Chebyshev.T_eval_one]
  norm_num

theorem boxCore_fst (x : ℝ) : boxCore x 0 = Real.cos x := by
  unfold boxCore
  rw [Real.cos_zero]
  ring

theorem boxCore_snd (y : ℝ) : boxCore 0 y = Real.cos y := by
  unfold boxCore
  rw [Real.cos_zero]
  ring

/-- On the axis `y = 0` the two variable extremal function is the one variable one. -/
theorem boxExtremal_fst (d : ℕ) (x : ℝ) :
    boxExtremal d x 0 = (1 - Real.cos ((d : ℝ) * x)) / 2 := by
  have h := Polynomial.Chebyshev.T_real_cos x (d : ℤ)
  rw [Int.cast_natCast] at h
  unfold boxExtremal
  rw [boxCore_fst, h]

/-- On the axis `x = 0` the two variable extremal function is the one variable one. -/
theorem boxExtremal_snd (d : ℕ) (y : ℝ) :
    boxExtremal d 0 y = (1 - Real.cos ((d : ℝ) * y)) / 2 := by
  have h := Polynomial.Chebyshev.T_real_cos y (d : ℤ)
  rw [Int.cast_natCast] at h
  unfold boxExtremal
  rw [boxCore_snd, h]

theorem boxExtremal_deriv2_fst (d : ℕ) :
    deriv (deriv (fun x : ℝ => boxExtremal d x 0)) 0 = (d : ℝ) ^ 2 / 2 := by
  have h : (fun x : ℝ => boxExtremal d x 0)
      = fun t : ℝ => (1 - Real.cos ((d : ℝ) * t)) / 2 :=
    funext (boxExtremal_fst d)
  rw [h]
  exact extremal_second_deriv d

theorem boxExtremal_deriv2_snd (d : ℕ) :
    deriv (deriv (fun y : ℝ => boxExtremal d 0 y)) 0 = (d : ℝ) ^ 2 / 2 := by
  have h : (fun y : ℝ => boxExtremal d 0 y)
      = fun t : ℝ => (1 - Real.cos ((d : ℝ) * t)) / 2 :=
    funext (boxExtremal_snd d)
  rw [h]
  exact extremal_second_deriv d

/-- For every `y`, the partial derivative in `x` vanishes on the line `x = 0`. -/
theorem boxExtremal_hasDerivAt_fst (d : ℕ) (y : ℝ) :
    HasDerivAt (fun x : ℝ => boxExtremal d x y) 0 0 := by
  have hc : HasDerivAt (fun x : ℝ => boxCore x y)
      (-Real.sin 0 * (1 + Real.cos y) / 2) 0 :=
    ((((Real.hasDerivAt_cos 0).const_add 1).mul_const (1 + Real.cos y)).div_const 2).sub_const 1
  have hP : HasDerivAt (fun z : ℝ => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval z)
      ((derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval (boxCore 0 y)) (boxCore 0 y) :=
    (Polynomial.Chebyshev.T ℝ (d : ℤ)).hasDerivAt (boxCore 0 y)
  have h1 : HasDerivAt (fun x : ℝ => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (boxCore x y))
      ((derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval (boxCore 0 y)
        * (-Real.sin 0 * (1 + Real.cos y) / 2)) 0 :=
    HasDerivAt.comp (h := fun x : ℝ => boxCore x y) (0 : ℝ) hP hc
  have h2 : HasDerivAt (fun x : ℝ => boxExtremal d x y)
      (-((derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval (boxCore 0 y)
        * (-Real.sin 0 * (1 + Real.cos y) / 2)) / 2) 0 :=
    (h1.const_sub 1).div_const 2
  refine h2.congr_deriv ?_
  rw [Real.sin_zero]
  ring

/-- For every `x`, the partial derivative in `y` vanishes on the line `y = 0`. -/
theorem boxExtremal_hasDerivAt_snd (d : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => boxExtremal d x y) 0 0 := by
  have hc : HasDerivAt (fun y : ℝ => boxCore x y)
      ((1 + Real.cos x) * -Real.sin 0 / 2) 0 :=
    ((((Real.hasDerivAt_cos 0).const_add 1).const_mul (1 + Real.cos x)).div_const 2).sub_const 1
  have hP : HasDerivAt (fun z : ℝ => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval z)
      ((derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval (boxCore x 0)) (boxCore x 0) :=
    (Polynomial.Chebyshev.T ℝ (d : ℤ)).hasDerivAt (boxCore x 0)
  have h1 : HasDerivAt (fun y : ℝ => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (boxCore x y))
      ((derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval (boxCore x 0)
        * ((1 + Real.cos x) * -Real.sin 0 / 2)) 0 :=
    HasDerivAt.comp (h := fun y : ℝ => boxCore x y) (0 : ℝ) hP hc
  have h2 : HasDerivAt (fun y : ℝ => boxExtremal d x y)
      (-((derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval (boxCore x 0)
        * ((1 + Real.cos x) * -Real.sin 0 / 2)) / 2) 0 :=
    (h1.const_sub 1).div_const 2
  refine h2.congr_deriv ?_
  rw [Real.sin_zero]
  ring

/-- The mixed second partial derivative `∂_y ∂_x` at the origin vanishes. -/
theorem boxExtremal_mixed_fst_snd (d : ℕ) :
    deriv (fun y : ℝ => deriv (fun x : ℝ => boxExtremal d x y) 0) 0 = 0 := by
  have h : (fun y : ℝ => deriv (fun x : ℝ => boxExtremal d x y) 0) = fun _ : ℝ => (0 : ℝ) :=
    funext fun y => (boxExtremal_hasDerivAt_fst d y).deriv
  rw [h]
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv

/-- The mixed second partial derivative `∂_x ∂_y` at the origin vanishes. -/
theorem boxExtremal_mixed_snd_fst (d : ℕ) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => boxExtremal d x y) 0) 0 = 0 := by
  have h : (fun x : ℝ => deriv (fun y : ℝ => boxExtremal d x y) 0) = fun _ : ℝ => (0 : ℝ) :=
    funext fun x => (boxExtremal_hasDerivAt_snd d x).deriv
  rw [h]
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv

/-- **The two variable extremal function.** `boxExtremal d x y = (1 - T_d(c(x, y))) / 2` with
`c(x, y) = (1 + cos x)(1 + cos y) / 2 - 1` has values in `[0, 1]`, vanishes at the origin, and
its Hessian at the origin is `(d² / 2) • 1`: both pure second partial derivatives are `d² / 2`
and both mixed second partial derivatives are `0`. -/
theorem boxExtremal_spec (d : ℕ) :
    (∀ x y : ℝ, 0 ≤ boxExtremal d x y) ∧ (∀ x y : ℝ, boxExtremal d x y ≤ 1) ∧
    boxExtremal d 0 0 = 0 ∧
    deriv (deriv (fun x : ℝ => boxExtremal d x 0)) 0 = (d : ℝ) ^ 2 / 2 ∧
    deriv (deriv (fun y : ℝ => boxExtremal d 0 y)) 0 = (d : ℝ) ^ 2 / 2 ∧
    deriv (fun y : ℝ => deriv (fun x : ℝ => boxExtremal d x y) 0) 0 = 0 ∧
    deriv (fun x : ℝ => deriv (fun y : ℝ => boxExtremal d x y) 0) 0 = 0 :=
  ⟨fun x y => (boxExtremal_bounds d x y).1, fun x y => (boxExtremal_bounds d x y).2,
    boxExtremal_zero d, boxExtremal_deriv2_fst d, boxExtremal_deriv2_snd d,
    boxExtremal_mixed_fst_snd d, boxExtremal_mixed_snd_fst d⟩

/-! ### Range form: `m ≤ ψ ≤ M` gives `ψ'' ≤ (d² / 2) (M - m)`

This is the form used in Step 3 of Theorem U: Bernstein applied to a function minus the midpoint
of its range. No assumption `m < M` is made. If `m = M` the function is constant and the bound
is `0 ≤ 0`. -/

/-- A scalar inequality. If `m ≤ q ≤ M` and `(M - m) * r = 1` with `r > 0`, then the affine image
`(M + m) r - 2 r q` of `q` lies in `[-1, 1]`. -/
theorem affine_abs_le_one (m M r q : ℝ) (hr : 0 < r) (hrR : (M - m) * r = 1)
    (h1 : m ≤ q) (h2 : q ≤ M) : |(M + m) * r - 2 * r * q| ≤ 1 := by
  have e1 : 0 ≤ (q - m) * r := mul_nonneg (by linarith) (le_of_lt hr)
  have e2 : 0 ≤ (M - q) * r := mul_nonneg (by linarith) (le_of_lt hr)
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- The even case in Chebyshev form, with a general range. If `θ ↦ ∑ a i * cos (ω i * θ)` has
values in `[m, M]` with `m < M` and all frequencies have absolute value at most `d`, then
`-2 ∑ a i (ω i)² ≤ d² (M - m)`. The polynomial fed to Mathlib's extremal theorem is
`(M + m) r - 2 r Q` with `r = (M - m)⁻¹`. -/
theorem chebSum_bound_range {ι : Type*} {d : ℕ} (s : Finset ι) (ω : ι → ℤ) (a : ι → ℝ)
    (hω : ∀ i ∈ s, (ω i).natAbs ≤ d) (m M : ℝ) (hmM : m < M)
    (h : ∀ θ : ℝ, m ≤ ∑ i ∈ s, a i * Real.cos ((ω i : ℝ) * θ) ∧
      ∑ i ∈ s, a i * Real.cos ((ω i : ℝ) * θ) ≤ M) :
    -(2 * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2) ≤ (d : ℝ) ^ 2 * (M - m) := by
  have hpos : 0 < M - m := by linarith
  obtain ⟨r, hr, hrR⟩ : ∃ r : ℝ, 0 < r ∧ (M - m) * r = 1 :=
    ⟨(M - m)⁻¹, inv_pos.mpr hpos, mul_inv_cancel₀ hpos.ne'⟩
  have hdegQ : (chebSum s ω a).natDegree ≤ d := chebSum_natDegree_le s ω a hω
  have hnatP : (C ((M + m) * r) - C (2 * r) * chebSum s ω a).natDegree ≤ d := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [natDegree_C]
      exact Nat.zero_le d
    · exact le_trans (natDegree_C_mul_le _ _) hdegQ
  have hdegP := natDegree_le_iff_degree_le.mp hnatP
  have hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(C ((M + m) * r) - C (2 * r) * chebSum s ω a).eval x| ≤ 1 := by
    intro x hx
    have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
    have hev : (chebSum s ω a).eval x
        = ∑ i ∈ s, a i * Real.cos ((ω i : ℝ) * Real.arccos x) := by
      have h' := chebSum_eval_cos s ω a (Real.arccos x)
      rw [hcos] at h'
      exact h'
    have hb := h (Real.arccos x)
    have hval : (C ((M + m) * r) - C (2 * r) * chebSum s ω a).eval x
        = (M + m) * r - 2 * r * ∑ i ∈ s, a i * Real.cos ((ω i : ℝ) * Real.arccos x) := by
      rw [eval_sub, eval_C, eval_C_mul, hev]
    rw [hval]
    exact affine_abs_le_one m M r _ hr hrR hb.1 hb.2
  have key := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n := d) (P := C ((M + m) * r) - C (2 * r) * chebSum s ω a) (k := 1) (x := (1 : ℝ))
    (le_refl (1 : ℝ)) hdegP hbnd
  have key' : (derivative (C ((M + m) * r) - C (2 * r) * chebSum s ω a)).eval 1
      ≤ (derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval 1 := key
  have hL : (derivative (C ((M + m) * r) - C (2 * r) * chebSum s ω a)).eval 1
      = -(2 * r * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2) := by
    rw [derivative_sub, derivative_C, zero_sub, eval_neg, derivative_C_mul, eval_C_mul,
      chebSum_derivative_eval_one]
  have hT : (derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval 1 = (d : ℝ) ^ 2 := by
    exact_mod_cast Polynomial.Chebyshev.derivative_T_eval_one (R := ℝ) (d : ℤ)
  have hfin : -(2 * r * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2) ≤ (d : ℝ) ^ 2 := by
    calc -(2 * r * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2)
        = (derivative (C ((M + m) * r) - C (2 * r) * chebSum s ω a)).eval 1 := hL.symm
      _ ≤ (derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval 1 := key'
      _ = (d : ℝ) ^ 2 := hT
  have hscale : -(2 * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2)
      = -(2 * r * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2) * (M - m) := by
    have e : -(2 * r * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2) * (M - m)
        = -(2 * ∑ i ∈ s, a i * (ω i : ℝ) ^ 2) * ((M - m) * r) := by ring
    rw [e, hrR, mul_one]
  rw [hscale]
  exact mul_le_mul_of_nonneg_right hfin (le_of_lt hpos)

/-- The range form for `trigSum`, at any point `t₀`. -/
theorem trigSum_second_deriv_le_range {ι : Type*} {d : ℕ} (s : Finset ι) (ω : ι → ℤ)
    (A B : ι → ℝ) (hω : ∀ i ∈ s, (ω i).natAbs ≤ d) (m M : ℝ)
    (hlo : ∀ t : ℝ, m ≤ trigSum s ω A B t) (hhi : ∀ t : ℝ, trigSum s ω A B t ≤ M) (t₀ : ℝ) :
    deriv (deriv (trigSum s ω A B)) t₀ ≤ (d : ℝ) ^ 2 / 2 * (M - m) := by
  have hmM : m ≤ M := le_trans (hlo 0) (hhi 0)
  rcases eq_or_lt_of_le hmM with he | hlt
  · have hconst : trigSum s ω A B = fun _ : ℝ => m :=
      funext fun t => le_antisymm ((hhi t).trans (le_of_eq he.symm)) (hlo t)
    have h1 : deriv (fun _ : ℝ => m) = fun _ : ℝ => (0 : ℝ) :=
      funext fun t => (hasDerivAt_const t m).deriv
    have h2 : deriv (fun _ : ℝ => (0 : ℝ)) t₀ = 0 := (hasDerivAt_const t₀ (0 : ℝ)).deriv
    have hval : deriv (deriv (trigSum s ω A B)) t₀ = 0 := by
      rw [hconst, h1]
      exact h2
    have hz : (d : ℝ) ^ 2 / 2 * (M - m) = 0 := by
      rw [he, sub_self, mul_zero]
    exact le_of_eq (hval.trans hz.symm)
  · have heven : ∀ θ : ℝ,
        m ≤ ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀))
            * Real.cos ((ω i : ℝ) * θ) ∧
        ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀))
            * Real.cos ((ω i : ℝ) * θ) ≤ M := by
      intro θ
      have h := trigSum_add_sub s ω A B t₀ θ
      have h1 := hlo (t₀ + θ)
      have h2 := hlo (t₀ - θ)
      have h3 := hhi (t₀ + θ)
      have h4 := hhi (t₀ - θ)
      constructor
      · linarith
      · linarith
    have key : -(2 * ∑ i ∈ s,
        (A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀))
          * (ω i : ℝ) ^ 2) ≤ (d : ℝ) ^ 2 * (M - m) :=
      chebSum_bound_range s ω
        (fun i => A i * Real.cos ((ω i : ℝ) * t₀) + B i * Real.sin ((ω i : ℝ) * t₀)) hω m M hlt
        heven
    have h2 := deriv_deriv_trigSum s ω A B t₀
    have hform : (d : ℝ) ^ 2 / 2 * (M - m) = (d : ℝ) ^ 2 * (M - m) / 2 := by ring
    rw [h2, hform]
    linarith

/-- **Bernstein step, range form, general.** A real trigonometric polynomial `ψ` with integer
frequencies of absolute value at most `d` and with `m ≤ ψ ≤ M` everywhere has second derivative
at most `(d² / 2) (M - m)` at every point. -/
theorem second_deriv_le_of_trig_range {ι : Type*} {d : ℕ} (s : Finset ι) (ω : ι → ℤ)
    (A B : ι → ℝ) (hω : ∀ i ∈ s, (ω i).natAbs ≤ d) (ψ : ℝ → ℝ)
    (hψ : ∀ t : ℝ, ψ t
      = ∑ i ∈ s, (A i * Real.cos ((ω i : ℝ) * t) + B i * Real.sin ((ω i : ℝ) * t)))
    (m M : ℝ) (hlo : ∀ t : ℝ, m ≤ ψ t) (hhi : ∀ t : ℝ, ψ t ≤ M) (t₀ : ℝ) :
    deriv (deriv ψ) t₀ ≤ (d : ℝ) ^ 2 / 2 * (M - m) := by
  have hψeq : ψ = trigSum s ω A B := funext hψ
  subst hψeq
  exact trigSum_second_deriv_le_range s ω A B hω m M hlo hhi t₀

/-- **Bernstein step, range form, one variable.** A real trigonometric polynomial `ψ` of degree
at most `d` (not necessarily even) with `m ≤ ψ ≤ M` everywhere has `ψ''(t₀) ≤ (d² / 2) (M - m)`
at every point `t₀`. -/
theorem bernstein_second_deriv_le_range (d : ℕ) (a b : ℕ → ℝ) (ψ : ℝ → ℝ)
    (hψ : ∀ t : ℝ, ψ t
      = ∑ k ∈ Finset.range (d + 1), (a k * Real.cos (k * t) + b k * Real.sin (k * t)))
    (m M : ℝ) (hlo : ∀ t : ℝ, m ≤ ψ t) (hhi : ∀ t : ℝ, ψ t ≤ M) (t₀ : ℝ) :
    deriv (deriv ψ) t₀ ≤ (d : ℝ) ^ 2 / 2 * (M - m) := by
  refine second_deriv_le_of_trig_range (Finset.range (d + 1)) (fun k : ℕ => (k : ℤ)) a b ?_ ψ ?_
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

/-- Range form in two variables, first variable. Only bounds along the line `y = y₀` are
needed. -/
theorem box_second_partial_fst_le_range (d : ℕ) (c : ℤ → ℤ → ℂ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ x y : ℝ, f x y
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re)
    (x₀ y₀ lo hi : ℝ) (hlo : ∀ x : ℝ, lo ≤ f x y₀) (hhi : ∀ x : ℝ, f x y₀ ≤ hi) :
    deriv (deriv (fun x : ℝ => f x y₀)) x₀ ≤ (d : ℝ) ^ 2 / 2 * (hi - lo) := by
  obtain ⟨A, B, hAB⟩ := box_slice_fst d c y₀
  exact second_deriv_le_of_trig_range
    (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ))
    (fun p : ℤ × ℤ => p.1) A B (box_freq_fst d) (fun x : ℝ => f x y₀)
    (fun x => (hf x y₀).trans (hAB x)) lo hi (fun x => hlo x) (fun x => hhi x) x₀

/-- Range form in two variables, second variable. Only bounds along the line `x = x₀` are
needed. -/
theorem box_second_partial_snd_le_range (d : ℕ) (c : ℤ → ℤ → ℂ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ x y : ℝ, f x y
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re)
    (x₀ y₀ lo hi : ℝ) (hlo : ∀ y : ℝ, lo ≤ f x₀ y) (hhi : ∀ y : ℝ, f x₀ y ≤ hi) :
    deriv (deriv (fun y : ℝ => f x₀ y)) y₀ ≤ (d : ℝ) ^ 2 / 2 * (hi - lo) := by
  obtain ⟨A, B, hAB⟩ := box_slice_snd d c x₀
  exact second_deriv_le_of_trig_range
    (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ))
    (fun p : ℤ × ℤ => p.2) A B (box_freq_snd d) (fun y : ℝ => f x₀ y)
    (fun y => (hf x₀ y).trans (hAB y)) lo hi (fun y => hlo y) (fun y => hhi y) y₀

/-- **Bernstein step, range form, two variables.** A real function `f` with Fourier support in
the box `[-d, d]²` and with `lo ≤ f ≤ hi` everywhere has both pure second partial derivatives at
most `(d² / 2) (hi - lo)` at every point. This is the inequality
`∂_x² φ ≤ (d² / 2) (max φ - min φ)` of Step 3 of Theorem U, for any lower bound `lo` and upper
bound `hi` of `f`. -/
theorem box_second_partials_le_range (d : ℕ) (c : ℤ → ℤ → ℂ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ x y : ℝ, f x y
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re)
    (lo hi : ℝ) (hlo : ∀ x y : ℝ, lo ≤ f x y) (hhi : ∀ x y : ℝ, f x y ≤ hi) (x₀ y₀ : ℝ) :
    deriv (deriv (fun x : ℝ => f x y₀)) x₀ ≤ (d : ℝ) ^ 2 / 2 * (hi - lo) ∧
    deriv (deriv (fun y : ℝ => f x₀ y)) y₀ ≤ (d : ℝ) ^ 2 / 2 * (hi - lo) :=
  ⟨box_second_partial_fst_le_range d c f hf x₀ y₀ lo hi (fun x => hlo x y₀) (fun x => hhi x y₀),
    box_second_partial_snd_le_range d c f hf x₀ y₀ lo hi (fun y => hlo x₀ y) (fun y => hhi x₀ y)⟩

end Qgeo.Bernstein

#print axioms Qgeo.Bernstein.second_deriv_le_of_trig
#print axioms Qgeo.Bernstein.bernstein_second_deriv_le
#print axioms Qgeo.Bernstein.bernstein_sharp
#print axioms Qgeo.Bernstein.box_second_partials_le
#print axioms Qgeo.Bernstein.box_bernstein
#print axioms Qgeo.Bernstein.box_isotropic_le
#print axioms Qgeo.Bernstein.boxExtremal_spec
#print axioms Qgeo.Bernstein.second_deriv_le_of_trig_range
#print axioms Qgeo.Bernstein.bernstein_second_deriv_le_range
#print axioms Qgeo.Bernstein.box_second_partial_fst_le_range
#print axioms Qgeo.Bernstein.box_second_partial_snd_le_range
#print axioms Qgeo.Bernstein.box_second_partials_le_range
