import Mathlib

/-!
# Definitions behind the constant 31/48 of Theorem K

Every definition below is copied from `qgeo/paper/app_kappa1.tex`:

* `L t = ∫₀¹ ds / (1 + t s²)` is `L(t) = L₀(t)` of Section "The closed form of J(A,b) for all
  A>0" (the line before eq. `appK:32`). It is defined as the integral, not through `arctan` or
  `artanh`. Only `t > -1` (that is `A > 0`) is ever used.
* `j0`, `j1`, `j2` are the closed forms of Lemma `appK:closed`, with `L = L(2A-1)`. They are
  taken as definitions here. That they equal the torus integrals `J(A,b)/π` (Lemma
  `appK:closed`) is proved separately from the integral definition in `Qgeo/TorusMain.lean`
  (`J_closed`).
* `Φ` and `κ` are Definition `appK:defkappa`.

At `A = 1/2` the closed forms divide by zero (Lean's `x / 0 = 0`), so the main theorem is stated
for `A ≠ 1/2`.
-/

noncomputable section

namespace Qgeo

/-- `L(t) = ∫₀¹ ds / (1 + t s²)` (app_kappa1.tex, definition of `L_n` with `n = 0`). -/
def L (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, 1 / (1 + t * s ^ 2)

/-- `j₀(A)` of Lemma `appK:closed`, with `L = L(2A-1)`. -/
def j0 (A : ℝ) : ℝ :=
  ((20 * A ^ 4 - 24 * A ^ 3 + 9 * A ^ 2 - 2 * A + 2) / (12 * A)
    - 2 * A * (A - 1) ^ 2 * L (2 * A - 1)) / (2 * A - 1) ^ 2

/-- `j₁(A)` of Lemma `appK:closed`, with `L = L(2A-1)`. -/
def j1 (A : ℝ) : ℝ :=
  (2 * (4 * A ^ 3 - 7 * A ^ 2 + 3 * A - 1) / (3 * A)
    - 4 * A * (A - 1) * L (2 * A - 1)) / (2 * A - 1) ^ 2

/-- `j₂(A)` of Lemma `appK:closed`, with `L = L(2A-1)`. -/
def j2 (A : ℝ) : ℝ :=
  (2 * (3 * A ^ 2 - 2 * A + 1) / (3 * A)
    + 4 * A * (A - 1) * L (2 * A - 1)) / (2 * A - 1) ^ 2

/-- `Φ(A) = j₀ - j₁² / (4 j₂)` (Definition `appK:defkappa`). -/
def Φ (A : ℝ) : ℝ := j0 A - j1 A ^ 2 / (4 * j2 A)

/-- `κ(A) = max(2, 4A) Φ(A)` (Definition `appK:defkappa`). -/
def κ (A : ℝ) : ℝ := max 2 (4 * A) * Φ A

end Qgeo
