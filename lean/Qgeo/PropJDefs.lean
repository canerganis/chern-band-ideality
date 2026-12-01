import Mathlib

/-!
# Definitions behind Proposition J

Copied from `qgeo/paper/main.tex` (Section 2 and the lines before Proposition `prop:J`):

* `k = (k_x, k_y)` runs over the torus, integrals over it are over the square `[-π, π]²` with
  Lebesgue measure;
* `p = 3/2 - (cos k_x + cos k_y)/2 - cos k_x cos k_y / 2`;
* `q_b = (1-b)(sin k_x + i sin k_y) + b(sin k_x cos k_y + i sin k_y cos k_x)`;
* `∂_z = (∂_x - i ∂_y)/2`;
* `J(b) = ∫ |∂_z(q_b/p)|² d²k`.

The partial derivatives are Mathlib's `deriv` of the one variable slices. At `k = 0`, where
`p = 0`, `deriv` returns a junk value; this is one point and does not change the integral.
Nothing else (no hand derived form of the integrand) is assumed: the reduction of the integrand
to a rational function of `cos k_x`, `cos k_y` is proved in `PropJ.lean`.
-/

noncomputable section

namespace Qgeo.PropJ

open Complex

/-- `p(k) = 3/2 - (cos k_x + cos k_y)/2 - cos k_x cos k_y / 2`. -/
def p (x y : ℝ) : ℝ :=
  3 / 2 - (Real.cos x + Real.cos y) / 2 - Real.cos x * Real.cos y / 2

/-- `q_b(k) = (1-b)(sin k_x + i sin k_y) + b(sin k_x cos k_y + i sin k_y cos k_x)`. -/
def q (b x y : ℝ) : ℂ :=
  (1 - b) * (Real.sin x + I * Real.sin y)
    + b * (Real.sin x * Real.cos y + I * Real.sin y * Real.cos x)

/-- `∂_z f = (∂_x f - i ∂_y f)/2`. -/
def dz (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (deriv (fun s => f s y) x - I * deriv (fun s => f x s) y) / 2

/-- The fundamental square `[-π, π]²` of the torus. -/
def square : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi

/-- `J(b) = ∫_{[-π,π]²} |∂_z(q_b/p)|² d²k`. -/
def J (b : ℝ) : ℝ :=
  ∫ k in square, ‖dz (fun x y => q b x y / (p x y : ℂ)) k.1 k.2‖ ^ 2

end Qgeo.PropJ
