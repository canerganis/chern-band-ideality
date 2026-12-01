import Qgeo.TorusData
import Qgeo.Dz
import Qgeo.TrigInt

/-!
# Algebraic identities for Lemma `appK:closed` (all checked by `ring` / `field_simp`)

Notation: `α = A + 1 - AX`, `β = A + (1-A)X`, `Q = 2A + 1 - (2A-1)X`, so `α² - β² = (1-X)Q`;
`t = 2A - 1`; `Xof t u = 1 - 2(1-u²)/(1+tu²)`.
-/

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Qgeo

def alX (A X : ℝ) : ℝ := A + 1 - A * X
def beX (A X : ℝ) : ℝ := A + (1 - A) * X
def Qx (A X : ℝ) : ℝ := 2 * A + 1 - (2 * A - 1) * X
def Xof (t u : ℝ) : ℝ := 1 - 2 * (1 - u ^ 2) / (1 + t * u ^ 2)

theorem pXY_eq (A X Y : ℝ) : pXY A X Y = alX A X - beX A X * Y := by
  unfold pXY alX beX; ring

/-- `G β⁴ = ∑ P_j (α - βY)^j`. -/
theorem G_expand (A b X Y : ℝ) :
    Gf A b X Y * beX A X ^ 4 = PP0 A b X + PP1 A b X * (alX A X - beX A X * Y)
      + PP2 A b X * (alX A X - beX A X * Y) ^ 2 + PP3 A b X * (alX A X - beX A X * Y) ^ 3
      + PP4 A b X * (alX A X - beX A X * Y) ^ 4 := by
  unfold Gf reNf pXY PP0 PP1 PP2 PP3 PP4 alX beX
  ring

theorem S2_eq (A X : ℝ) : alX A X ^ 2 - beX A X ^ 2 = (1 - X) * Qx A X := by
  unfold alX beX Qx; ring

/-- The polynomial identity behind `Rodd_eq`. -/
theorem Rodd_key (A b X : ℝ) :
    4 * (2 * ((1 - X) * Qx A X) ^ 3 * PP3 A b X + 2 * ((1 - X) * Qx A X) ^ 2 * alX A X * PP2 A b X
      + (1 - X) * Qx A X * (2 * alX A X ^ 2 + beX A X ^ 2) * PP1 A b X
      + alX A X * (2 * alX A X ^ 2 + 3 * beX A X ^ 2) * PP0 A b X) = NR A b X * (1 - X) ^ 4 := by
  unfold PP0 PP1 PP2 PP3 NR alX beX Qx
  ring

/-- `Rodd = (P₃ + P₂ Mp₂ + P₁ Mp₃ + P₀ Mp₄)/(β⁴ S²) = NR/(8 β⁴ Q⁴)`. -/
theorem Rodd_eq (A b X : ℝ) (hX : X ≠ 1) (hβ : beX A X ≠ 0) (hQ : Qx A X ≠ 0) :
    (PP3 A b X + PP2 A b X * Mp 2 (alX A X) (beX A X) + PP1 A b X * Mp 3 (alX A X) (beX A X)
      + PP0 A b X * Mp 4 (alX A X) (beX A X)) / (beX A X ^ 4 * (alX A X ^ 2 - beX A X ^ 2))
      = NR A b X / (8 * beX A X ^ 4 * Qx A X ^ 4) := by
  have h1 : 1 - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hX)
  have key := Rodd_key A b X
  simp only [Mp]
  rw [S2_eq]
  generalize PP0 A b X = p0 at key ⊢
  generalize PP1 A b X = p1 at key ⊢
  generalize PP2 A b X = p2 at key ⊢
  generalize PP3 A b X = p3 at key ⊢
  generalize NR A b X = nr at key ⊢
  generalize alX A X = a at key ⊢
  generalize beX A X = c at key hβ ⊢
  generalize Qx A X = q at key hQ ⊢
  have hS : (1 - X) * q ≠ 0 := mul_ne_zero h1 hQ
  generalize hSd : (1 - X) * q = S at key hS ⊢
  have e1 : p3 + p2 * (a / S) + p1 * ((2 * a ^ 2 + c ^ 2) / (2 * S ^ 2))
      + p0 * (a * (2 * a ^ 2 + 3 * c ^ 2) / (2 * S ^ 3))
      = (2 * S ^ 3 * p3 + 2 * S ^ 2 * a * p2 + S * (2 * a ^ 2 + c ^ 2) * p1
        + a * (2 * a ^ 2 + 3 * c ^ 2) * p0) / (2 * S ^ 3) := by
    field_simp
  rw [e1, div_div, div_eq_div_iff (by positivity) (by positivity)]
  subst hSd
  linear_combination (2 * c ^ 4 * q ^ 4) * key

theorem Xof_eq (t u : ℝ) (h : 1 + t * u ^ 2 ≠ 0) :
    Xof t u = ((t + 2) * u ^ 2 - 1) / (1 + t * u ^ 2) := by
  unfold Xof
  rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  ring

/-- `NR(Xof u) (1 + tu²)⁷ = NU(u)` with `A = (1+t)/2`. -/
theorem NU_eq (t b u : ℝ) (h : 1 + t * u ^ 2 ≠ 0) :
    NR ((1 + t) / 2) b (Xof t u) * (1 + t * u ^ 2) ^ 7 = NU t b u := by
  rw [Xof_eq t u h]
  unfold NR NU
  field_simp
  ring

/-- Partial fractions of the `u` integrand. -/
theorem gU_pf (t b u : ℝ) (ht : 0 < t) :
    -(1 + t) * NU t b u / (32 * (1 + t) ^ 4 * (t + u ^ 2) ^ 4 * (1 + t * u ^ 2))
      = pa0 t b + pa1 t b * u ^ 2 + pa2 t b * u ^ 4 + bk1 t b / (t + u ^ 2)
        + bk2 t b / (t + u ^ 2) ^ 2 + bk3 t b / (t + u ^ 2) ^ 3 + bk4 t b / (t + u ^ 2) ^ 4
        + cc t b / (1 + t * u ^ 2) := by
  have h1 : 0 < t + u ^ 2 := by positivity
  have h2 : 0 < 1 + t * u ^ 2 := by positivity
  have h3 : (0 : ℝ) < 1 + t := by linarith
  unfold NU pa0 pa1 pa2 bk1 bk2 bk3 bk4 cc
  field_simp
  ring

end Qgeo
