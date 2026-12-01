import Mathlib

/-!
# Proposition J: the algebra

Polynomial and rational identities used in `PropJ.lean`. Nothing here is a definition the reader
has to trust: every function below is an auxiliary closed form, and each one is tied to the
integral of `PropJDefs.lean` by a theorem in `PropJ.lean`.

The closed forms were found with sympy (scratch scripts, not part of the proof); Lean checks the
identities.

* `RP b X Y`: the integrand `|∂_z(q_b/p)|²` as a rational function of `X = cos k_x`,
  `Y = cos k_y` (`dens_alg`).
* Inner integral: with `X = 1 - 2σ²` (that is `σ = |sin(k_x/2)|`) and `D = (1+σ²) - (1-σ²) Y`
  (which is `p`), an antiderivative in `y` of `RP` is
  `c4 y + sin y · T(cos y)/D³ + (K/2σ) Θ(y)` with `Θ' = 2σ/D` (`inner_alg`). Its increment over
  `[-π, π]` is `2π (c4 + K/(2σ)) = π fP(σ)` (`inner_value`).
* Outer integral: `d/du [cos u · QP(sin u)/(1 + sin u)³] = fP(sin u)` (`outer_alg`).
-/

noncomputable section

namespace Qgeo.PropJ

/-- `p` as a polynomial in `X = cos k_x`, `Y = cos k_y`. -/
def pP (X Y : ℝ) : ℝ := 3 / 2 - (X + Y) / 2 - X * Y / 2

/-- Real part of `N = p ∂_z q - q ∂_z p`, with `sin² = 1 - cos²` substituted. -/
def NrP (b X Y : ℝ) : ℝ :=
  -(X^2*Y*b + X^2*b + X*Y^2*b - 8*X*Y*b + 2*X*Y + 3*X*b - 2*X + Y^2*b + 3*Y*b - 2*Y - 2*b + 2) / 4

/-- Imaginary part of `N` is `sin k_x sin k_y · MP`. -/
def MP (b X Y : ℝ) : ℝ := (Y - X) * (2 * b - 1) / 4

/-- `|∂_z(q_b/p)|² = (Re N² + Im N²)/p⁴` as a function of `cos k_x`, `cos k_y`. -/
def RP (b X Y : ℝ) : ℝ :=
  (NrP b X Y ^ 2 + (1 - X^2) * (1 - Y^2) * MP b X Y ^ 2) / pP X Y ^ 4

/-! ## The inner integral -/

def c4 (b s : ℝ) : ℝ := (-s^2/4 + s^2*b - (5*s^2-1)/4*b^2) / (1-s^2)^3

def Kc (b s : ℝ) : ℝ := (s^2*(s^10 - 10*s^8 + 25*s^6 - 27*s^4 + 22*s^2 + 5)/32
  - s^2*(s^10 - 12*s^8 + 34*s^6 - 42*s^4 + 33*s^2 + 2)/8 * b
  + s^2*(s^10 - 15*s^8 + 47*s^6 - 65*s^4 + 56*s^2 - 8)/8 * b^2) / (1-s^2)^3

def t0 (b s : ℝ) : ℝ := (s^2*(3*s^12 - 19*s^10 - 43*s^8 + 122*s^6 - 87*s^4 - 39*s^2 - 33)/96
  - s^2*(3*s^12 - 25*s^10 - 38*s^8 + 128*s^6 - 75*s^4 - 71*s^2 - 18)/24 * b
  + s^2*(3*s^12 - 34*s^10 - 16*s^8 + 122*s^6 - 75*s^4 - 120*s^2 + 24)/24 * b^2) / (1-s^2)^2

def t1 (b s : ℝ) : ℝ := (-s^2*(s^10 - 8*s^8 + 9*s^6 + 5*s^4 - 16*s^2 - 11)/16
  + s^2*(s^10 - 10*s^8 + 14*s^6 + 8*s^4 - 27*s^2 - 6)/4 * b
  - s^2*(s^10 - 13*s^8 + 25*s^6 + 7*s^4 - 48*s^2 + 8)/4 * b^2) / (1-s^2)

def t2 (b s : ℝ) : ℝ := s^2*(3*s^8 - 29*s^6 + 72*s^4 - 57*s^2 - 33)/96
  - s^2*(3*s^8 - 35*s^6 + 97*s^4 - 91*s^2 - 18)/24 * b
  + s^2*(3*s^8 - 44*s^6 + 141*s^4 - 168*s^2 + 24)/24 * b^2

/-- `T(Y) = t0 + t1 Y + t2 Y²`. -/
def Tp (b s Y : ℝ) : ℝ := t0 b s + t1 b s * Y + t2 b s * Y^2

/-- `T'(Y)`. -/
def Tp' (b s Y : ℝ) : ℝ := t1 b s + 2 * t2 b s * Y

/-- `D = p` at `cos k_x = 1 - 2σ²`, `cos k_y = Y`. -/
def Dp (s Y : ℝ) : ℝ := (1 + s^2) - (1 - s^2) * Y

theorem pP_eq_Dp (s Y : ℝ) : pP (1 - 2 * s^2) Y = Dp s Y := by unfold pP Dp; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The derivative of the inner antiderivative is the integrand. -/
theorem inner_alg (b s Y : ℝ) (hs : 1 - s^2 ≠ 0) (hD : Dp s Y ≠ 0) :
    c4 b s + (Y * Tp b s Y - (1 - Y^2) * Tp' b s Y) / Dp s Y ^ 3
      - 3 * (1 - s^2) * (1 - Y^2) * Tp b s Y / Dp s Y ^ 4 + Kc b s / Dp s Y
      = RP b (1 - 2*s^2) Y := by
  rw [RP, pP_eq_Dp]
  unfold c4 Kc Tp Tp' t0 t1 t2 NrP MP
  field_simp
  unfold Dp
  ring

/-- `fP(σ)`: the inner integral divided by `π`, at `σ = |sin(k_x/2)|`. -/
def fP (b s : ℝ) : ℝ :=
  ((-s*(s^7 + 3*s^6 - 4*s^5 - 20*s^4 - 20*s^3 - 4*s^2 + s - 5))
    + (4*s*(s^7 + 3*s^6 - 6*s^5 - 26*s^4 - 23*s^3 + 3*s^2 + 10*s - 2)) * b
    + (-4*(s^8 + 3*s^7 - 9*s^6 - 35*s^5 - 28*s^4 + 12*s^3 + 20*s^2 - 4*s - 4)) * b^2)
    / (32 * (1 + s)^3)

theorem inner_value (b s : ℝ) (h1 : 1 - s^2 ≠ 0) (h2 : 1 + s ≠ 0) :
    2 * (c4 b s + Kc b s / (2 * s)) = fP b s := by
  unfold c4 Kc fP
  field_simp
  ring

/-! ## The outer integral -/

/-- `QP(σ)`, in Horner form. -/
def QP (b s : ℝ) : ℝ :=
  -(256*b^2 - 176*b + 69)/480 + s * (-(176*b^2 - 176*b + 69)/160 + s * (-(104*b^2 - 139*b + 51)/120
    + s * (-(32*b^2 - 29*b + 7)/24 + s * (-(22*b^2 - 16*b + 3)/16 + s * (-(94*b^2 - 64*b + 11)/240
    + s * (3*(2*b - 1)^2/160 + s * ((2*b - 1)^2/160)))))))

/-- `QP'(σ)`. -/
def QP' (b s : ℝ) : ℝ :=
  -(176*b^2 - 176*b + 69)/160 + 2 * s * (-(104*b^2 - 139*b + 51)/120)
    + 3 * s^2 * (-(32*b^2 - 29*b + 7)/24) + 4 * s^3 * (-(22*b^2 - 16*b + 3)/16)
    + 5 * s^4 * (-(94*b^2 - 64*b + 11)/240) + 6 * s^5 * (3*(2*b - 1)^2/160)
    + 7 * s^6 * ((2*b - 1)^2/160)

theorem outer_alg (b s : ℝ) (h : 1 + s ≠ 0) :
    ((-s * QP b s + (1 - s^2) * QP' b s) * (1 + s)^3
      - (1 - s^2) * (3 * (1 + s)^2) * QP b s) / ((1 + s)^3)^2 = fP b s := by
  unfold QP QP' fP
  field_simp
  ring

theorem QP_zero (b : ℝ) : QP b 0 = -(256*b^2 - 176*b + 69)/480 := by unfold QP; ring

/-! ## The integrand -/

/-- The integrand from the partial derivatives: with `a, c` the `x` derivatives of the real and
imaginary parts of `q/p` and `d, e` the `y` derivatives, `|∂_z(q/p)|² = ((a+e)/2)² + ((c-d)/2)²`
equals `RP`. Here `sx = sin k_x`, `cx = cos k_x`, and so on. -/
theorem dens_alg (b sx cx sy cy : ℝ) (hx : sx^2 + cx^2 = 1) (hy : sy^2 + cy^2 = 1)
    (hP : pP cx cy ≠ 0) :
    let P := pP cx cy
    let px := (sx + sx * cy) / 2
    let py := (sy + sy * cx) / 2
    let qr := (1 - b) * sx + b * (sx * cy)
    let qi := (1 - b) * sy + b * (sy * cx)
    let a := (((1 - b) * cx + b * (cx * cy)) * P - qr * px) / P^2
    let c := ((-(b * (sy * sx))) * P - qi * px) / P^2
    let d := ((-(b * (sx * sy))) * P - qr * py) / P^2
    let e := (((1 - b) * cy + b * (cy * cx)) * P - qi * py) / P^2
    ((a + e) / 2)^2 + ((c - d) / 2)^2 = RP b cx cy := by
  intro P px py qr qi a c d e
  have hre : (a + e) / 2 = NrP b cx cy / P^2 := by
    have : (a + e) / 2 = (((1 - b) * cx + b * (cx * cy)) * P - qr * px
        + (((1 - b) * cy + b * (cy * cx)) * P - qi * py)) / 2 / P^2 := by
      simp only [a, e]; field_simp
    rw [this]
    congr 1
    simp only [P, px, py, qr, qi, pP, NrP]
    linear_combination (-(cy + 1) * (cy * b - b + 1) / 4) * hx
      + (-(cx + 1) * (cx * b - b + 1) / 4) * hy
  have him : (c - d) / 2 = sx * sy * MP b cx cy / P^2 := by
    simp only [c, d, P, px, py, qr, qi, pP, MP]
    field_simp
    ring
  rw [hre, him, RP, div_pow, div_pow, mul_pow, mul_pow]
  have hsx : sx^2 = 1 - cx^2 := by linarith
  have hsy : sy^2 = 1 - cy^2 := by linarith
  rw [hsx, hsy]
  simp only [P]
  field_simp

theorem RP_nonneg (b X Y : ℝ) (hX : X^2 ≤ 1) (hY : Y^2 ≤ 1) : 0 ≤ RP b X Y := by
  unfold RP
  apply div_nonneg
  · have h1 : 0 ≤ (1 - X^2) * (1 - Y^2) := mul_nonneg (by linarith) (by linarith)
    have := mul_nonneg h1 (sq_nonneg (MP b X Y))
    nlinarith [sq_nonneg (NrP b X Y)]
  · positivity

theorem Dp_pos (s Y : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hY : Y ≤ 1) : 0 < Dp s Y := by
  have h1 : 0 ≤ (1 - s^2) * (1 - Y) := mul_nonneg (by nlinarith) (by linarith)
  have h2 : 0 < s^2 := by positivity
  unfold Dp; nlinarith

theorem pP_pos (X Y : ℝ) (hX0 : -1 ≤ X) (hX1 : X < 1) (hY : Y ≤ 1) : 0 < pP X Y := by
  unfold pP; nlinarith

end Qgeo.PropJ
