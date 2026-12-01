import Qgeo.Main

/-!
# The torus integral `J(A, b)` and the integral-defined `κ`: definitions

Goal of this file: start the 31/48 inequality from the integral definition instead of the
closed forms of Lemma `appK:closed`.

Definitions, copied from the paper:
* `main.tex`, Section 2: `k = (k_x, k_y) ∈ 𝕋² = ℝ²/2πℤ²`, `z = k_x + i k_y`,
  `∂_z = (∂_x - i ∂_y)/2`; integrals over `𝕋²` are over the square `[-π, π]²` with Lebesgue
  measure.
* app_kappa1.tex, eq. after `appK:31`: `p_A = (A+1) - A(cos k_x + cos k_y) - (1-A) cos k_x cos k_y`.
* app_kappa1.tex, Section `appK:sec:qb`: `q_b = (1-b)(sin k_x + i sin k_y)
  + b(sin k_x cos k_y + i sin k_y cos k_x)` and `J(A,b) = ∫_𝕋 |∂_z(q_b/p_A)|²`.
* Definition `appK:defkappa`: `Φ(A) = min_b J(A,b)/π`, `κ(A) = max(2, 4A) Φ(A)`.

`deriv` is used for the partial derivatives; at `k = 0` (where `p_A = 0`) its value is a junk
value, which does not matter for the integral (one point). A numerical check of this
normalisation (finite differences, midpoint rule) is `sim/check_norm.py`.

Only definitions here. The theorems (Lemma `appK:closed` from the integral, the integral-defined
31/48 inequality, Proposition 3.2) are in `Qgeo/TorusMain.lean`.
-/

noncomputable section

namespace Qgeo

open Complex MeasureTheory

/-- `p_A(k)`. -/
def pA (A x y : ℝ) : ℝ :=
  (A + 1) - A * (Real.cos x + Real.cos y) - (1 - A) * Real.cos x * Real.cos y

/-- `q_b(k)`. -/
def qb (b x y : ℝ) : ℂ :=
  (1 - b) * (Real.sin x + Complex.I * Real.sin y)
    + b * (Real.sin x * Real.cos y + Complex.I * Real.sin y * Real.cos x)

/-- `∂_z f = (∂_x f - i ∂_y f)/2`. -/
def dz (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (deriv (fun s => f s y) x - Complex.I * deriv (fun s => f x s) y) / 2

/-- `|∂_z(q_b/p_A)|²` at `k = (x, y)`. -/
def Jdens (A b x y : ℝ) : ℝ := ‖dz (fun x y => qb b x y / (pA A x y : ℂ)) x y‖ ^ 2

/-- The fundamental square `[-π, π]²` of `𝕋²`. -/
def square : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi

/-- `J(A, b) = ∫_𝕋 |∂_z(q_b/p_A)|² d²k`. -/
def Jint (A b : ℝ) : ℝ := ∫ k in square, Jdens A b k.1 k.2

/-- `Φ(A) = min_b J(A, b)/π`, as an infimum over the family `q_b` (Definition `appK:defkappa`;
the reduction from all admissible profiles to this family, Lemma `appK:sym`, is not formalized). -/
def PhiInt (A : ℝ) : ℝ := ⨅ b : ℝ, Jint A b / Real.pi

/-- `κ(A) = max(2, 4A) Φ(A)`, with `Φ` from the integral. -/
def kappaInt (A : ℝ) : ℝ := max 2 (4 * A) * PhiInt A

end Qgeo

