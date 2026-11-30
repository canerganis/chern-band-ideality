import Mathlib

/-!
# Rational lower bounds for two-variable polynomials on a box

This is item 1 of Step 4 in the proof of Proposition `appK:prop5` (app_kappa1.tex) and the
function `bounds` of `cert_kappa1.py`: on a box `[x₀, x₁] × [y₀, y₁]` with `x₀, y₀ ≥ 0`, a
monomial `c xⁱ yʲ` is at least `c x₀ⁱ y₀ʲ` if `c ≥ 0` and at least `c x₁ⁱ y₁ʲ` if `c < 0`.

A polynomial is a list of monomials `(i, j, c)` meaning `c xⁱ yʲ` with `c : ℚ`; `evalP` evaluates
it over `ℝ` and `loP` computes the lower bound over `ℚ`. `loP_le` is the soundness theorem.
-/

namespace Qgeo

/-- Value of `∑ c xⁱ yʲ` at real `x, y`. -/
noncomputable def evalP : List (ℕ × ℕ × ℚ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (i, j, c) :: p, x, y => (c : ℝ) * x ^ i * y ^ j + evalP p x y

/-- The corner lower bound of `∑ c xⁱ yʲ` on `[x₀, x₁] × [y₀, y₁]`, computed in `ℚ`. -/
def loP : List (ℕ × ℕ × ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ
  | [], _, _, _, _ => 0
  | (i, j, c) :: p, x0, x1, y0, y1 =>
      (if 0 ≤ c then c * x0 ^ i * y0 ^ j else c * x1 ^ i * y1 ^ j) + loP p x0 x1 y0 y1

/-- The corner upper bound of `∑ c xⁱ yʲ` on `[x₀, x₁] × [y₀, y₁]`, computed in `ℚ`. -/
def hiP : List (ℕ × ℕ × ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ
  | [], _, _, _, _ => 0
  | (i, j, c) :: p, x0, x1, y0, y1 =>
      (if 0 ≤ c then c * x1 ^ i * y1 ^ j else c * x0 ^ i * y0 ^ j) + hiP p x0 x1 y0 y1

theorem loP_le (p : List (ℕ × ℕ × ℚ)) {x0 x1 y0 y1 : ℚ} {x y : ℝ}
    (hx0 : (0 : ℝ) ≤ x0) (hx : (x0 : ℝ) ≤ x) (hx1 : x ≤ x1)
    (hy0 : (0 : ℝ) ≤ y0) (hy : (y0 : ℝ) ≤ y) (hy1 : y ≤ y1) :
    (loP p x0 x1 y0 y1 : ℝ) ≤ evalP p x y := by
  have hxn : 0 ≤ x := hx0.trans hx
  have hyn : 0 ≤ y := hy0.trans hy
  induction p with
  | nil => simp [loP, evalP]
  | cons m p ih =>
    obtain ⟨i, j, c⟩ := m
    have m0 : (x0 : ℝ) ^ i * (y0 : ℝ) ^ j ≤ x ^ i * y ^ j :=
      mul_le_mul (pow_le_pow_left₀ hx0 hx i) (pow_le_pow_left₀ hy0 hy j)
        (pow_nonneg hy0 j) (pow_nonneg hxn i)
    have m1 : x ^ i * y ^ j ≤ (x1 : ℝ) ^ i * (y1 : ℝ) ^ j :=
      mul_le_mul (pow_le_pow_left₀ hxn hx1 i) (pow_le_pow_left₀ hyn hy1 j)
        (pow_nonneg hyn j) (pow_nonneg (hxn.trans hx1) i)
    simp only [loP, evalP]
    split_ifs with hc
    · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
      push_cast
      have := mul_le_mul_of_nonneg_left m0 hc'
      simp only [mul_assoc] at this ⊢
      linarith
    · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hc))
      push_cast
      have := mul_le_mul_of_nonpos_left m1 hc'
      simp only [mul_assoc] at this ⊢
      linarith

theorem le_hiP (p : List (ℕ × ℕ × ℚ)) {x0 x1 y0 y1 : ℚ} {x y : ℝ}
    (hx0 : (0 : ℝ) ≤ x0) (hx : (x0 : ℝ) ≤ x) (hx1 : x ≤ x1)
    (hy0 : (0 : ℝ) ≤ y0) (hy : (y0 : ℝ) ≤ y) (hy1 : y ≤ y1) :
    evalP p x y ≤ (hiP p x0 x1 y0 y1 : ℝ) := by
  have hxn : 0 ≤ x := hx0.trans hx
  have hyn : 0 ≤ y := hy0.trans hy
  induction p with
  | nil => simp [hiP, evalP]
  | cons m p ih =>
    obtain ⟨i, j, c⟩ := m
    have m0 : (x0 : ℝ) ^ i * (y0 : ℝ) ^ j ≤ x ^ i * y ^ j :=
      mul_le_mul (pow_le_pow_left₀ hx0 hx i) (pow_le_pow_left₀ hy0 hy j)
        (pow_nonneg hy0 j) (pow_nonneg hxn i)
    have m1 : x ^ i * y ^ j ≤ (x1 : ℝ) ^ i * (y1 : ℝ) ^ j :=
      mul_le_mul (pow_le_pow_left₀ hxn hx1 i) (pow_le_pow_left₀ hyn hy1 j)
        (pow_nonneg hyn j) (pow_nonneg (hxn.trans hx1) i)
    simp only [hiP, evalP]
    split_ifs with hc
    · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
      push_cast
      have := mul_le_mul_of_nonneg_left m1 hc'
      simp only [mul_assoc] at this ⊢
      linarith
    · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hc))
      push_cast
      have := mul_le_mul_of_nonpos_left m0 hc'
      simp only [mul_assoc] at this ⊢
      linarith

end Qgeo
