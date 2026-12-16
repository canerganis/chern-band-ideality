import Mathlib

/-!
# The Chebyshev range factor `s_d`

Paper: `qgeo/paper/main.tex`, Theorem `thm:rangeD` (line 176) and its proof in Appendix
`app:rangeD` (lines 638 to 649); `qgeo/proof.md` Theorem 3, Section 4b (lines 109 to 124).

The range `d` family is the range one family multiplied by `s_d(c) + ε` with
`s_d(c) = (1 - T_d(c)) / (d² (1 - c))`, `c = (1 + cos k_x)(1 + cos k_y)/2 - 1`, `p = 1 - c`,
`ε = ρ² / (2 sin²(π/d))`. This file proves the facts about `s_d` that the proof uses.

* `cheb_factor`: the fixed statement (main.tex 643 and 646).
* `chebFactor_natDegree`: the degree is exactly `d - 1` (main.tex 643).
* `chebFactor_eval_eq_zero_iff`, `chebFactor_eval_cos_two_pi_mul`: the zeros of `s_d` in
  `[-1, 1]` are the points `c ≠ 1` with `T_d(c) = 1`, e.g. `cos (2πj/d)`, `1 ≤ j < d`.
* `chebFactor_pos_of_cos_lt`, `chebFactor_zero_le_cos`: every zero satisfies
  `c ≤ cos (2π/d)`, and `cos (2π/d)` is a zero (the bound is sharp). This is the fact behind
  `ε = ρ²/(2 sin²(π/d))` (main.tex 647).
* `chebFactor_small_near_zeros`: the `o(1)` form used in step 3 (main.tex 647):
  `s_d < η` forces `c ≤ cos (2π/d) + δ`, i.e. `p ≥ 2 sin²(π/d) - δ`.
* `eps_mul_p_ge`: `ε p ≥ ρ²` wherever `c ≤ cos (2π/d)` (main.tex 647, last region).
* `chebFactor_core`: `|s_d(c) - 1| ≤ K (1 - c)` (main.tex 647, core: `s_d ≥ 1 - C|z|²`).
* `chebFactor_shift_max`, `chebFactor_shift_pos`: `(s_d + ε) p ≤ 2/d² + 2ε` and `> 0` off
  `c = 1` (proof.md 124, Sonuç).
* `torus_cheb_profile`: on the torus, `p · s_d(c)` has values in `[0, 2/d²]` and attains
  `2/d²` (main.tex 646).
-/

namespace Qgeo.ChebFactor

open Polynomial

/-- `T_d (cos θ) = cos (d θ)` with a natural number index. -/
theorem T_eval_cos (d : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ) = Real.cos ((d : ℝ) * θ) := by
  have h := Polynomial.Chebyshev.T_real_cos θ (d : ℤ)
  rw [Int.cast_natCast] at h
  exact h

/-- The numerator quotient `Q = (T_d - 1) / (X - 1)`, so that `(X - 1) Q = T_d - 1`. -/
noncomputable def chebNum (d : ℕ) : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ (d : ℤ) - 1) /ₘ (X - C 1)

/-- The Chebyshev range factor `s_d = Q / d²` (main.tex 641). -/
noncomputable def chebFactor (d : ℕ) : ℝ[X] :=
  C (1 / (d : ℝ) ^ 2) * chebNum d

theorem chebNum_mul (d : ℕ) :
    (X - C 1) * chebNum d = Polynomial.Chebyshev.T ℝ (d : ℤ) - 1 := by
  unfold chebNum
  rw [mul_divByMonic_eq_iff_isRoot]
  show (Polynomial.Chebyshev.T ℝ (d : ℤ) - 1).eval 1 = 0
  rw [eval_sub, Polynomial.Chebyshev.T_eval_one, eval_one, sub_self]

theorem chebNum_eval (d : ℕ) (c : ℝ) :
    (1 - c) * (chebNum d).eval c = 1 - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval c := by
  have h := congrArg (fun p : ℝ[X] => p.eval c) (chebNum_mul d)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one] at h
  linear_combination -h

/-- The defining identity `(1 - c) s_d(c) = (1 - T_d(c)) / d²` (main.tex 641 and 646). -/
theorem chebFactor_eval (d : ℕ) (c : ℝ) :
    (1 - c) * (chebFactor d).eval c
      = (1 - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval c) / (d : ℝ) ^ 2 := by
  unfold chebFactor
  rw [eval_C_mul, ← chebNum_eval d c]
  ring

/-- `Q(1) = T_d'(1) = d²` (main.tex 643: `s_d(1) = T_d'(1)/d²`). -/
theorem chebNum_eval_one (d : ℕ) : (chebNum d).eval 1 = (d : ℝ) ^ 2 := by
  have h := congrArg (fun p : ℝ[X] => (derivative p).eval 1) (chebNum_mul d)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_one,
    sub_zero, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
    one_mul, add_zero] at h
  have hT : (derivative (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval 1 = (d : ℝ) ^ 2 := by
    exact_mod_cast Polynomial.Chebyshev.derivative_T_eval_one (R := ℝ) (d : ℤ)
  rw [h, hT]

/-- `s_d(1) = 1` (main.tex 643). -/
theorem chebFactor_eval_one (d : ℕ) (hd : 0 < d) : (chebFactor d).eval 1 = 1 := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  unfold chebFactor
  rw [eval_C_mul, chebNum_eval_one]
  field_simp

theorem natDegree_T_sub_one (d : ℕ) (hd : 0 < d) :
    (Polynomial.Chebyshev.T ℝ (d : ℤ) - 1).natDegree = d := by
  have hT : (Polynomial.Chebyshev.T ℝ (d : ℤ)).natDegree = d := by
    rw [Polynomial.Chebyshev.natDegree_T ℝ (d : ℤ)]
    exact Int.natAbs_natCast d
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, hT]; exact hd), hT]

/-- `s_d` is a polynomial of degree exactly `d - 1` (main.tex 643). -/
theorem chebFactor_natDegree (d : ℕ) (hd : 0 < d) : (chebFactor d).natDegree = d - 1 := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have ha : (1 / (d : ℝ) ^ 2) ≠ 0 := by positivity
  unfold chebFactor
  rw [natDegree_C_mul ha]
  unfold chebNum
  rw [natDegree_divByMonic _ (monic_X_sub_C 1), natDegree_X_sub_C, natDegree_T_sub_one d hd]

/-- `T_d ∈ [-1, 1]` on `[-1, 1]`. -/
theorem T_mem (d : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    -1 ≤ (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval c ∧
      (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval c ≤ 1 :=
  Set.mem_Icc.mp (Polynomial.Chebyshev.eval_T_real_mem_Icc (d : ℤ) hc)

/-- `s_d ≥ 0` on `[-1, 1]` (main.tex 643). -/
theorem chebFactor_nonneg (d : ℕ) (hd : 0 < d) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (chebFactor d).eval c := by
  rcases eq_or_lt_of_le hc.2 with h1 | h1
  · rw [h1, chebFactor_eval_one d hd]; norm_num
  · have hT := T_mem d hc
    have hprod : 0 ≤ (1 - c) * (chebFactor d).eval c := by
      rw [chebFactor_eval]
      apply div_nonneg <;> nlinarith [sq_nonneg (d : ℝ)]
    by_contra hneg
    push Not at hneg
    have : (1 - c) * (chebFactor d).eval c < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    linarith

/-- `s_d p = (1 - T_d(c))/d² ≤ 2/d²` on `[-1, 1]` (main.tex 646). -/
theorem chebFactor_mul_le (d : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - c) * (chebFactor d).eval c ≤ 2 / (d : ℝ) ^ 2 := by
  rw [chebFactor_eval]
  have hT := T_mem d hc
  apply div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Equality `s_d p = 2/d²` at `c = cos (π/d)`, where `T_d(c) = -1` (main.tex 646). -/
theorem chebFactor_mul_cos_pi_div (d : ℕ) (hd : 0 < d) :
    (1 - Real.cos (Real.pi / d)) * (chebFactor d).eval (Real.cos (Real.pi / d))
      = 2 / (d : ℝ) ^ 2 := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  rw [chebFactor_eval, T_eval_cos]
  have : (d : ℝ) * (Real.pi / d) = Real.pi := by field_simp
  rw [this, Real.cos_pi]
  ring

theorem cos_mem_Icc' (θ : ℝ) : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

open Polynomial in
/-- The Chebyshev range factor: a real polynomial `S` of degree at most `d - 1` with
`(1 - c) * S(c) = (1 - T_d(c)) / d²`, `S(1) = 1`, `S ≥ 0` on `[-1, 1]`,
`(1 - c) * S(c) ≤ 2 / d²` on `[-1, 1]`, and the value `2 / d²` is attained there.
Paper: main.tex 641 (definition), 643 (degree, `s_d ≥ 0`, `s_d(1) = 1`), 646 (maximum
`2/d²`, equality where `T_d(c) = -1`). -/
theorem cheb_factor (d : ℕ) (hd : 0 < d) :
    ∃ S : ℝ[X], S.natDegree ≤ d - 1 ∧
      (∀ c : ℝ, (1 - c) * S.eval c = (1 - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval c) / (d : ℝ) ^ 2) ∧
      S.eval 1 = 1 ∧
      (∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ S.eval c) ∧
      (∀ c ∈ Set.Icc (-1 : ℝ) 1, (1 - c) * S.eval c ≤ 2 / (d : ℝ) ^ 2) ∧
      (∃ c ∈ Set.Icc (-1 : ℝ) 1, (1 - c) * S.eval c = 2 / (d : ℝ) ^ 2) :=
  ⟨chebFactor d, (chebFactor_natDegree d hd).le, chebFactor_eval d, chebFactor_eval_one d hd,
    fun _ hc => chebFactor_nonneg d hd hc, fun _ hc => chebFactor_mul_le d hc,
    ⟨Real.cos (Real.pi / d), cos_mem_Icc' _, chebFactor_mul_cos_pi_div d hd⟩⟩

/-! ### Zeros of the factor -/

/-- For `d = 1` the factor is the constant `1` (main.tex 643: "for `d = 1` the multiplier
is `1`"). -/
theorem chebFactor_one_eval (c : ℝ) : (chebFactor 1).eval c = 1 := by
  rcases eq_or_ne c 1 with h | h
  · rw [h]; exact chebFactor_eval_one 1 one_pos
  · have e := chebFactor_eval 1 c
    have hT : (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval c = c := by
      simp [Polynomial.Chebyshev.T_one]
    rw [hT] at e
    have h1 : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have : (1 - c) * (chebFactor 1).eval c = (1 - c) * 1 := by rw [e]; norm_num
    exact mul_left_cancel₀ h1 this

/-- The zeros of `s_d` are exactly the points `c ≠ 1` with `T_d(c) = 1` (these create the
zeros of the limit field that the shift `ε` handles, main.tex 643 and 647). -/
theorem chebFactor_eval_eq_zero_iff (d : ℕ) (hd : 0 < d) (c : ℝ) :
    (chebFactor d).eval c = 0 ↔ c ≠ 1 ∧ (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval c = 1 := by
  have hd' : (d : ℝ) ^ 2 ≠ 0 := by
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
    positivity
  constructor
  · intro h
    refine ⟨fun h1 => ?_, ?_⟩
    · rw [h1, chebFactor_eval_one d hd] at h; exact one_ne_zero h
    · have e := chebFactor_eval d c
      rw [h, mul_zero] at e
      have : 1 - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval c = 0 := by
        rcases div_eq_zero_iff.mp e.symm with h2 | h2
        · exact h2
        · exact absurd h2 hd'
      linarith
  · rintro ⟨h1, hT⟩
    have e := chebFactor_eval d c
    rw [hT, sub_self, zero_div] at e
    rcases mul_eq_zero.mp e with h2 | h2
    · exact absurd (sub_eq_zero.mp h2).symm h1
    · exact h2

/-- The points `cos (2πj/d)`, `1 ≤ j < d`, are zeros of `s_d` in `[-1, 1)`. -/
theorem chebFactor_eval_cos_two_pi_mul (d j : ℕ) (hj : 1 ≤ j) (hjd : j < d) :
    (chebFactor d).eval (Real.cos ((j : ℝ) * (2 * Real.pi) / d)) = 0 := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le j) hjd
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjdR : (j : ℝ) < d := by exact_mod_cast hjd
  rw [chebFactor_eval_eq_zero_iff d hd]
  refine ⟨?_, ?_⟩
  · intro h
    have hpos : 0 < (j : ℝ) * (2 * Real.pi) / d := by positivity
    have hlt : (j : ℝ) * (2 * Real.pi) / d < 2 * Real.pi := by
      rw [div_lt_iff₀ hdR]
      nlinarith [Real.pi_pos]
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).mp h
    linarith
  · rw [T_eval_cos]
    have : (d : ℝ) * ((j : ℝ) * (2 * Real.pi) / d) = (j : ℝ) * (2 * Real.pi) := by
      field_simp
    rw [this, Real.cos_nat_mul_two_pi]

/-- The largest zero: `s_d(cos (2π/d)) = 0` for `d ≥ 2`, so the bound in
`chebFactor_pos_of_cos_lt` is sharp. -/
theorem chebFactor_zero_at_cos (d : ℕ) (hd : 2 ≤ d) :
    (chebFactor d).eval (Real.cos (2 * Real.pi / d)) = 0 := by
  have h := chebFactor_eval_cos_two_pi_mul d 1 le_rfl (by omega)
  rw [Nat.cast_one, one_mul] at h
  exact h

/-- `s_d > 0` on `(cos (2π/d), 1]`, for `d ≥ 2`. Every zero of `s_d` in `[-1, 1]` therefore
lies in `[-1, cos (2π/d)]` (main.tex 647: "there `c ≤ cos(2π/d) + o(1)`"). -/
theorem chebFactor_pos_of_cos_lt (d : ℕ) (hd : 2 ≤ d) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (hlt : Real.cos (2 * Real.pi / d) < c) : 0 < (chebFactor d).eval c := by
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  rcases eq_or_lt_of_le hc.2 with h1 | h1
  · rw [h1, chebFactor_eval_one d hd0]; norm_num
  · set θ := Real.arccos c with hθ
    have hcos : Real.cos θ = c := Real.cos_arccos hc.1 hc.2
    have hθpos : 0 < θ := Real.arccos_pos.mpr h1
    have hθpi : θ ≤ Real.pi := Real.arccos_le_pi c
    have hθlt : θ < 2 * Real.pi / d := by
      by_contra hge
      push Not at hge
      have h2 : 0 ≤ 2 * Real.pi / d := by positivity
      have := Real.cos_le_cos_of_nonneg_of_le_pi h2 hθpi hge
      linarith
    have hdθpos : 0 < (d : ℝ) * θ := by positivity
    have hdθlt : (d : ℝ) * θ < 2 * Real.pi := by
      have := (lt_div_iff₀ hdpos).mp hθlt
      linarith
    have hne : Real.cos ((d : ℝ) * θ) ≠ 1 := by
      intro h
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hdθlt).mp h
      linarith
    have hT : (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval c < 1 := by
      rw [← hcos, T_eval_cos]
      exact lt_of_le_of_ne (Real.cos_le_one _) hne
    have hprod : 0 < (1 - c) * (chebFactor d).eval c := by
      rw [chebFactor_eval]
      apply div_pos (by linarith) (by positivity)
    exact pos_of_mul_pos_right hprod (by linarith)

/-- Zeros of `s_d` in `[-1, 1]` satisfy `c ≤ cos (2π/d)` (for `d ≥ 2`). -/
theorem chebFactor_zero_le_cos (d : ℕ) (hd : 2 ≤ d) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (h0 : (chebFactor d).eval c = 0) : c ≤ Real.cos (2 * Real.pi / d) := by
  by_contra h
  push Not at h
  have := chebFactor_pos_of_cos_lt d hd hc h
  linarith

/-- `1 - cos (2π/d) = 2 sin²(π/d)`, so `c ≤ cos (2π/d)` gives `p = 1 - c ≥ 2 sin²(π/d)`
(main.tex 647). -/
theorem p_ge_of_le_cos (d : ℕ) {c : ℝ} (hc : c ≤ Real.cos (2 * Real.pi / d)) :
    2 * Real.sin (Real.pi / d) ^ 2 ≤ 1 - c := by
  have e : Real.cos (2 * Real.pi / d) = 1 - 2 * Real.sin (Real.pi / d) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub]
    congr 1
    ring
  linarith

/-- With `ε = ρ²/(2 sin²(π/d))`, `ε p ≥ ρ²` wherever `c ≤ cos (2π/d)`, for `d ≥ 2`
(main.tex 643 choice of `ε`, and 647: `|h| ≥ ε(p - ν) = ρ²(1 - o(1))`). -/
theorem eps_mul_p_ge (d : ℕ) (hd : 2 ≤ d) (ρ : ℝ) {c : ℝ}
    (hc : c ≤ Real.cos (2 * Real.pi / d)) :
    ρ ^ 2 ≤ ρ ^ 2 / (2 * Real.sin (Real.pi / d) ^ 2) * (1 - c) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hs : 0 < Real.sin (Real.pi / d) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hdpos]
    nlinarith [Real.pi_pos]
  have hs2 : 0 < 2 * Real.sin (Real.pi / d) ^ 2 := by positivity
  have hp := p_ge_of_le_cos d hc
  calc ρ ^ 2 = ρ ^ 2 / (2 * Real.sin (Real.pi / d) ^ 2) * (2 * Real.sin (Real.pi / d) ^ 2) := by
        field_simp
    _ ≤ ρ ^ 2 / (2 * Real.sin (Real.pi / d) ^ 2) * (1 - c) :=
        mul_le_mul_of_nonneg_left hp (div_nonneg (sq_nonneg ρ) hs2.le)

/-- The `o(1)` statement of step 3 (main.tex 647): for fixed `d ≥ 2` and every `δ > 0` there is
`η > 0` such that on `[-1, 1]`, `s_d(c) < η` forces `c ≤ cos (2π/d) + δ`, hence
`p = 1 - c ≥ 2 sin²(π/d) - δ`. -/
theorem chebFactor_small_near_zeros (d : ℕ) (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ c ∈ Set.Icc (-1 : ℝ) 1, (chebFactor d).eval c < η →
      c ≤ Real.cos (2 * Real.pi / d) + δ ∧ 2 * Real.sin (Real.pi / d) ^ 2 - δ ≤ 1 - c := by
  set a := Real.cos (2 * Real.pi / d) + δ with ha
  have hcont : ContinuousOn (fun c => (chebFactor d).eval c) (Set.Icc a 1) :=
    (chebFactor d).continuous.continuousOn
  have hposK : ∀ b ∈ Set.Icc a 1, (0 : ℝ) < (chebFactor d).eval b := by
    intro b hb
    have hb1 : -1 ≤ b := by linarith [Real.neg_one_le_cos (2 * Real.pi / d), hb.1]
    exact chebFactor_pos_of_cos_lt d hd ⟨hb1, hb.2⟩ (by linarith [hb.1])
  obtain ⟨η, hη, hηle⟩ := (isCompact_Icc : IsCompact (Set.Icc a 1)).exists_forall_le' hcont hposK
  refine ⟨η, hη, fun c hc hlt => ?_⟩
  have hca : c ≤ a := by
    by_contra h
    push Not at h
    have := hηle c ⟨h.le, hc.2⟩
    linarith
  refine ⟨hca, ?_⟩
  have e : Real.cos (2 * Real.pi / d) = 1 - 2 * Real.sin (Real.pi / d) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub]
    congr 1
    ring
  linarith

/-- Core estimate (main.tex 647, "`s_d ≥ 1 - C|z|²`"): there is `K` with
`|s_d(c) - 1| ≤ K (1 - c)` on `[-1, 1]`. Near `k = 0`, `1 - c = p ≈ |z|²/2`. -/
theorem chebFactor_core (d : ℕ) (hd : 0 < d) :
    ∃ K : ℝ, ∀ c ∈ Set.Icc (-1 : ℝ) 1, |(chebFactor d).eval c - 1| ≤ K * (1 - c) := by
  set R : ℝ[X] := (chebFactor d - 1) /ₘ (X - C 1) with hR
  have hmul : (X - C 1) * R = chebFactor d - 1 := by
    rw [hR, mul_divByMonic_eq_iff_isRoot]
    show (chebFactor d - 1).eval 1 = 0
    rw [eval_sub, chebFactor_eval_one d hd, eval_one, sub_self]
  have hcont : ContinuousOn (fun c => |R.eval c|) (Set.Icc (-1 : ℝ) 1) :=
    R.continuous.abs.continuousOn
  obtain ⟨m, hm, hmax⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_isMaxOn
    ⟨1, by norm_num, le_rfl⟩ hcont
  refine ⟨|R.eval m|, fun c hc => ?_⟩
  have e := congrArg (fun p : ℝ[X] => p.eval c) hmul
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one] at e
  have hRc : |R.eval c| ≤ |R.eval m| := isMaxOn_iff.mp hmax c hc
  rw [← e, abs_mul, abs_of_nonpos (by linarith [hc.2] : c - 1 ≤ 0)]
  have h1c : 0 ≤ -(c - 1) := by linarith [hc.2]
  calc -(c - 1) * |R.eval c| ≤ -(c - 1) * |R.eval m| := mul_le_mul_of_nonneg_left hRc h1c
    _ = |R.eval m| * (1 - c) := by ring

/-- Shifted factor (proof.md 124, Sonuç): for `ε ≥ 0`, `(s_d + ε) p ≤ 2/d² + 2ε` on
`[-1, 1]`. -/
theorem chebFactor_shift_max (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ((chebFactor d).eval c + ε) * (1 - c) ≤ 2 / (d : ℝ) ^ 2 + 2 * ε := by
  have h := chebFactor_mul_le d hc
  have h2 : ε * (1 - c) ≤ ε * 2 := mul_le_mul_of_nonneg_left (by linarith [hc.1]) hε
  nlinarith

/-- Shifted factor: for `ε > 0` and `d ≥ 1`, `(s_d + ε) p > 0` on `[-1, 1)`, so the only zero
of the limit profile `(s_d + ε) p` is at `c = 1`, i.e. `k = 0` (main.tex 645, proof.md 124). -/
theorem chebFactor_shift_pos (d : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) (hc1 : c < 1) :
    0 < ((chebFactor d).eval c + ε) * (1 - c) := by
  have := chebFactor_nonneg d hd hc
  apply mul_pos (by linarith) (by linarith)

/-! ### On the torus -/

/-- `c(x, y) = (1 + cos x)(1 + cos y)/2 - 1`, the same formula as `Qgeo.boxCore` in
`lean/Qgeo/Bernstein.lean` (main.tex 639). -/
noncomputable def torusCore (x y : ℝ) : ℝ :=
  (1 + Real.cos x) * (1 + Real.cos y) / 2 - 1

/-- `c = 2 cos²(x/2) cos²(y/2) - 1` (main.tex 184 and 639). -/
theorem torusCore_eq (x y : ℝ) :
    torusCore x y = 2 * Real.cos (x / 2) ^ 2 * Real.cos (y / 2) ^ 2 - 1 := by
  have hx : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have hy : Real.cos y = 2 * Real.cos (y / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  unfold torusCore
  rw [hx, hy]
  ring

theorem torusCore_mem_Icc (x y : ℝ) : torusCore x y ∈ Set.Icc (-1 : ℝ) 1 := by
  have hx1 := Real.neg_one_le_cos x
  have hx2 := Real.cos_le_one x
  have hy1 := Real.neg_one_le_cos y
  have hy2 := Real.cos_le_one y
  have ha : 0 ≤ 1 + Real.cos x := by linarith
  have hb : 0 ≤ 1 + Real.cos y := by linarith
  have h0 : 0 ≤ (1 + Real.cos x) * (1 + Real.cos y) := mul_nonneg ha hb
  have h4 : (1 + Real.cos x) * (1 + Real.cos y) ≤ 2 * 2 :=
    mul_le_mul (by linarith) (by linarith) hb (by norm_num)
  unfold torusCore
  constructor <;> linarith

theorem torusCore_fst (x : ℝ) : torusCore x 0 = Real.cos x := by
  unfold torusCore
  rw [Real.cos_zero]
  ring

/-- On the torus, with `c = (1 + cos x)(1 + cos y)/2 - 1` and `p = 1 - c`, the limit profile
`f = p · s_d(c)` has values in `[0, 2/d²]` and attains `2/d²` (at `(π/d, 0)`)
(main.tex 646: "`s_d p = (1 - T_d(c))/d² ≤ 2/d²`, with equality where `T_d(c) = -1`"). -/
theorem torus_cheb_profile (d : ℕ) (hd : 0 < d) :
    (∀ x y : ℝ, 0 ≤ (1 - torusCore x y) * (chebFactor d).eval (torusCore x y) ∧
      (1 - torusCore x y) * (chebFactor d).eval (torusCore x y) ≤ 2 / (d : ℝ) ^ 2) ∧
    (1 - torusCore (Real.pi / d) 0) * (chebFactor d).eval (torusCore (Real.pi / d) 0)
      = 2 / (d : ℝ) ^ 2 := by
  refine ⟨fun x y => ⟨?_, chebFactor_mul_le d (torusCore_mem_Icc x y)⟩, ?_⟩
  · have hc := torusCore_mem_Icc x y
    exact mul_nonneg (by linarith [hc.2]) (chebFactor_nonneg d hd hc)
  · rw [torusCore_fst]
    exact chebFactor_mul_cos_pi_div d hd

end Qgeo.ChebFactor

#print axioms Qgeo.ChebFactor.cheb_factor
#print axioms Qgeo.ChebFactor.chebFactor_natDegree
#print axioms Qgeo.ChebFactor.chebFactor_eval_eq_zero_iff
#print axioms Qgeo.ChebFactor.chebFactor_eval_cos_two_pi_mul
#print axioms Qgeo.ChebFactor.chebFactor_zero_at_cos
#print axioms Qgeo.ChebFactor.chebFactor_pos_of_cos_lt
#print axioms Qgeo.ChebFactor.chebFactor_zero_le_cos
#print axioms Qgeo.ChebFactor.eps_mul_p_ge
#print axioms Qgeo.ChebFactor.chebFactor_small_near_zeros
#print axioms Qgeo.ChebFactor.chebFactor_core
#print axioms Qgeo.ChebFactor.chebFactor_shift_max
#print axioms Qgeo.ChebFactor.chebFactor_shift_pos
#print axioms Qgeo.ChebFactor.torus_cheb_profile
