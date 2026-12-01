import Mathlib

/-!
# Definitions behind Lemma `appK:sym`, Lemma `appK:cubic` and the `A = 0` value

Copied from `qgeo/paper/main.tex` (Section 2, "Models") and `qgeo/paper/app_kappa1.tex`
(Sections `appK:sec:conv`, `appK:sec:normal`, `appK:sec:qb`, `appK:sec:A0`):

* `k = (k_x, k_y) ∈ 𝕋² = ℝ²/2πℤ²`, integrals over `𝕋²` are over the square `[-π, π]²` with
  Lebesgue measure.
* `∂_z = (∂_x - i ∂_y)/2`, `∂_z̄ = (∂_x + i ∂_y)/2`. The partial derivatives are Mathlib's
  `deriv` of the one variable slices.
* Range `d` means `Σ_{|R_x|,|R_y| ≤ d} c_R e^{i k·R}`; a complex trigonometric polynomial of
  range one has complex `c_R` with `|R_x|, |R_y| ≤ 1`.
* `𝒬 = {q̃ of range one : q̃(0) = 0, ∂_z q̃(0) = 1, ∂_z̄ q̃(0) = 0}`.
* `J(q, f) = ∫_{f > 0} |∂_z(q/f)|² d²k ∈ [0, ∞]`. This is a lower Lebesgue integral (`∫⁻`), so
  the value `∞` is allowed, as in the paper.
* The normal form `p = (A+1) - A(cos k_x + cos k_y) - (1-A) cos k_x cos k_y
  + s₁ sin k_x (1 - cos k_y) + s₂ sin k_y (1 - cos k_x)`; `p_A` is the case `s₁ = s₂ = 0`.
* `q_b = (1-b)(sin k_x + i sin k_y) + b(sin k_x cos k_y + i sin k_y cos k_x)` and
  `J(A, b) = ∫_𝕋 |∂_z(q_b/p_A)|²`.
* `p̄ = max p`.

Nothing else is assumed. `pA`, `qb`, `dz` and `square` have the same bodies as in
`Qgeo/Torus.lean`, so they agree with the definitions there by `rfl`.
-/

noncomputable section

namespace Qgeo.Sym

open Complex MeasureTheory
open scoped ENNReal

/-- The fundamental square `[-π, π]²` of `𝕋²`. -/
def square : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi

/-- `∂_z f = (∂_x f - i ∂_y f)/2`. -/
def dz (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (deriv (fun s => f s y) x - Complex.I * deriv (fun s => f x s) y) / 2

/-- `∂_z̄ f = (∂_x f + i ∂_y f)/2`. -/
def dzb (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (deriv (fun s => f s y) x + Complex.I * deriv (fun s => f x s) y) / 2

/-- `q` is a complex trigonometric polynomial of range one:
`q(k) = Σ_{|m|,|n| ≤ 1} c_{mn} e^{i(m k_x + n k_y)}`. -/
def RangeOne (q : ℝ → ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ,
    q x y = ∑ m ∈ ({-1, 0, 1} : Finset ℤ), ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
      c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))

/-- The admissible transverse profiles `𝒬`. -/
def Q : Set (ℝ → ℝ → ℂ) :=
  {q | RangeOne q ∧ q 0 0 = 0 ∧ dz q 0 0 = 1 ∧ dzb q 0 0 = 0}

/-- `J(q, f) = ∫_{f > 0} |∂_z(q/f)|² d²k`, with values in `[0, ∞]`. -/
def J (q : ℝ → ℝ → ℂ) (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ k in square ∩ {k | 0 < f k.1 k.2},
    ENNReal.ofReal (‖dz (fun x y => q x y / (f x y : ℂ)) k.1 k.2‖ ^ 2)

/-- `p_A(k)`. -/
def pA (A x y : ℝ) : ℝ :=
  (A + 1) - A * (Real.cos x + Real.cos y) - (1 - A) * Real.cos x * Real.cos y

/-- The normal form of a range one profile, with the cubic terms `s₁`, `s₂`. -/
def pN (A s₁ s₂ x y : ℝ) : ℝ :=
  pA A x y + s₁ * Real.sin x * (1 - Real.cos y) + s₂ * Real.sin y * (1 - Real.cos x)

/-- `q_b(k)`. -/
def qb (b x y : ℝ) : ℂ :=
  (1 - b) * (Real.sin x + Complex.I * Real.sin y)
    + b * (Real.sin x * Real.cos y + Complex.I * Real.sin y * Real.cos x)

/-- `J(A, b) = ∫_𝕋 |∂_z(q_b/p_A)|²`, with values in `[0, ∞]`. -/
def JAb (A b : ℝ) : ℝ≥0∞ :=
  ∫⁻ k in square, ENNReal.ofReal (‖dz (fun x y => qb b x y / (pA A x y : ℂ)) k.1 k.2‖ ^ 2)

/-- `p̄ = max p` over `𝕋²`. -/
def pbar (p : ℝ → ℝ → ℝ) : ℝ := sSup ((fun k : ℝ × ℝ => p k.1 k.2) '' square)

end Qgeo.Sym
