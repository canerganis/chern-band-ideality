import Qgeo.SymBasic

/-!
# Lemma `appK:cubic`: the algebra

`NumV` is `2 p² ∂_z(q/p)` written in `cos k_x, sin k_x, cos k_y, sin k_y` (the numerator of
`dzq`). For `q ∈ 𝒬` it splits as `N₃(sin k_x, sin k_y) + Rem`, where `N₃` is a homogeneous cubic and
every term of `Rem` contains one of `X², XY, Y², XUV, YUV` (`X = 1 - cos k_x`, `Y = 1 - cos k_y`,
`U = sin k_x`, `V = sin k_y`), so `Rem = O(|k|⁴)`. The only inputs are `sin² + cos² = 1` and `i² = -1`.

The coefficients and the cofactors of the `linear_combination` were computed with sympy
(`sim/gen_cubic.py`); Lean checks the identity, nothing is trusted.

`a₀ + i a₃ = (s₁ + i s₂)/2` (`ca0_add`): if `(s₁, s₂) ≠ 0`, the cubic does not vanish on both axes.
-/

noncomputable section

namespace Qgeo.Sym

open Complex (I)

/-- `T9` at given values of `cos k_x, sin k_x, cos k_y, sin k_y`. -/
def T9v (d : Fin 9 → ℂ) (cx sx cy sy : ℂ) : ℂ :=
  d 0 + d 1 * cx + d 2 * cy + d 3 * (cx * cy) + d 4 * sx + d 5 * sy + d 6 * (sx * cy)
    + d 7 * (cx * sy) + d 8 * (sx * sy)

def pNv (A s1 s2 cx sx cy sy : ℂ) : ℂ :=
  (A + 1) - A * (cx + cy) - (1 - A) * cx * cy + s1 * sx * (1 - cy) + s2 * sy * (1 - cx)

def pNxv (A s1 s2 cx sx cy sy : ℂ) : ℂ :=
  A * sx + (1 - A) * sx * cy + s1 * cx * (1 - cy) + s2 * sy * sx

def pNyv (A s1 s2 cx sx cy sy : ℂ) : ℂ :=
  A * sy + (1 - A) * cx * sy + s1 * sx * sy + s2 * cy * (1 - cx)

/-- `2 p² ∂_z(q/p)` for `q = T9 d`, `p = pN A s₁ s₂`. -/
def NumV (d : Fin 9 → ℂ) (A s1 s2 cx sx cy sy : ℂ) : ℂ :=
  (T9v (dX d) cx sx cy sy - I * T9v (dY d) cx sx cy sy) * pNv A s1 s2 cx sx cy sy
    - T9v d cx sx cy sy * (pNxv A s1 s2 cx sx cy sy - I * pNyv A s1 s2 cx sx cy sy)

def ca0 (d : Fin 9 → ℂ) (s1 s2 : ℂ) : ℂ := -d 8*I/2 + I*s2/2
def ca1 (d : Fin 9 → ℂ) (s1 s2 : ℂ) : ℂ := -d 1*I/2 + d 2*I/2 - d 8/2 + I*s1 - s2/2
def ca2 (d : Fin 9 → ℂ) (s1 s2 : ℂ) : ℂ := -d 1/2 + d 2/2 + d 8*I/2 - I*s2 - s1/2
def ca3 (d : Fin 9 → ℂ) (s1 s2 : ℂ) : ℂ := d 8/2 - I*s1/2

/-- The cubic part `N₃(U, V)`. -/
def N3V (d : Fin 9 → ℂ) (s1 s2 u v : ℂ) : ℂ :=
  ca0 d s1 s2 * u ^ 3 + ca1 d s1 s2 * u ^ 2 * v + ca2 d s1 s2 * u * v ^ 2 + ca3 d s1 s2 * v ^ 3

def r1 (d : Fin 9 → ℂ) (A s1 s2 u v Y : ℂ) : ℂ :=
  -A*Y*d 7*I - A*d 1*I*v - A*d 3*I*v + Y*d 1*I*s2 - Y*d 8*I*s1 - d 1*I*s2 + d 1*I*v/2 + d 2*I*v/2 - d 3*I*s2 + d 7*I - d 8*I*u/2 - d 8*v/2 + I*s2*u/2 - s2*v/2
def r2 (d : Fin 9 → ℂ) (A s1 s2 u v Y : ℂ) : ℂ :=
  A*Y*d 6 + A*d 8*I*u - A*d 8*v - 2*A - Y*d 2*s1 + Y*d 8*s2 - d 1*s1 + d 2*I*s2 + d 3*I*s2 - d 3*s1 + d 6*I*s2*u + d 6*s2*v + d 6 - d 7*I*s1*u - d 7*I - d 7*s1*v + 2*d 8*I*s1 - 2*d 8*s2 + I*s1*v - I*s2*u
def r3 (d : Fin 9 → ℂ) (A s1 s2 u v : ℂ) : ℂ :=
  A*d 2*u + A*d 3*u - d 1*u/2 + d 2*s1 - d 2*u/2 + d 3*s1 - d 6 + d 8*I*u/2 + d 8*v/2 - I*s1*v/2 - s1*u/2
def r4 (d : Fin 9 → ℂ) (A s1 : ℂ) : ℂ := A*I - d 1*I*s1 - d 3*I*s1 + d 6*I - I
def r5 (d : Fin 9 → ℂ) (A s2 : ℂ) : ℂ := -A*I + d 2*s2 + d 3*s2 - d 7 + I

/-- The remainder, `O(|k|⁴)`. -/
def RemV (d : Fin 9 → ℂ) (A s1 s2 u v X Y : ℂ) : ℂ :=
  X ^ 2 * r1 d A s1 s2 u v Y + X * Y * r2 d A s1 s2 u v Y + Y ^ 2 * r3 d A s1 s2 u v
    + X * u * v * r4 d A s1 + Y * u * v * r5 d A s2

theorem NumV_eq (d : Fin 9 → ℂ) (A s1 s2 cx sx cy sy : ℂ)
    (h0 : d 0 = -(d 1 + d 2 + d 3)) (h4 : d 4 = 1 - d 6) (h5 : d 5 = I - d 7)
    (hx : sx ^ 2 + cx ^ 2 = 1) (hy : sy ^ 2 + cy ^ 2 = 1) :
    NumV d A s1 s2 cx sx cy sy = N3V d s1 s2 sx sy + RemV d A s1 s2 sx sy (1 - cx) (1 - cy) := by
  simp only [NumV, T9v, dX, dY, Matrix.cons_val, pNv, pNxv, pNyv, N3V, RemV, ca0, ca1, ca2, ca3,
    r1, r2, r3, r4, r5]
  rw [h0, h4, h5]
  linear_combination (A*cy^2*d 6 - 2*A*cy*d 6 + A*cy*d 8*sy + A*cy + A*d 6 - A*d 8*sy - A + cy^2*d 3*s1 - cy^2*d 6 + cy^2*d 8*I*s1 + cy*d 1*s1 - cy*d 3*s1 - cy*d 6*s2*sy + cy*d 6 + cy*d 7*s1*sy - cy*d 8*I*s1 - cy*d 8*sy - cy + d 1*I*sy/2 - d 1*s1 - d 2*I*sy/2 + d 6*s2*sy - d 7*s1*sy + d 8*I*s1*sy^2 + d 8*I*sx/2 - d 8*s2*sy^2 + d 8*sy/2 - I*s2*sx/2 - s2*sy/2) * hx
    + (-A*cx^2*d 7*I + 2*A*cx*d 7*I - A*cx*d 8*I*sx - A*cx*I^2 - A*d 7*I + A*d 8*I*sx + A*I^2 - cx^2*d 3*I*s2 + cx^2*d 7*I - cx^2*d 8*I*s1 - cx*d 2*I*s2 + cx*d 3*I*s2 - cx*d 6*I*s2*sx + cx*d 7*I*s1*sx - cx*d 7*I + cx*d 8*I*sx + cx*d 8*s2 + cx*I^2 + d 1*sx/2 + d 2*I*s2 - d 2*sx/2 + d 6*I*s2*sx - d 7*I*s1*sx + d 8*I*s1 - d 8*I*sx/2 - d 8*s2 - d 8*sy/2 + I^2*s1*sx + I*s1*sy/2 + s1*sx/2) * hy
    + (A*cx*cy - A*cx - A*cy + A + cx - cy*s1*sx - cy + s1*sx) * Complex.I_sq

theorem ca0_add (d : Fin 9 → ℂ) (s1 s2 : ℂ) : ca0 d s1 s2 + I * ca3 d s1 s2 = (s1 + I * s2) / 2 := by
  simp only [ca0, ca3]
  linear_combination (-s1 / 2) * Complex.I_sq

end Qgeo.Sym
