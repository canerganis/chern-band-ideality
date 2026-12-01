import Qgeo.Torus

/-!
# `|∂_z(q_b/p_A)|² = G(cos k_x, cos k_y)/p_A⁴` away from the zeros of `p_A`

This is the "by hand" part of what `exact_J_A.py` uses (app_kappa1.tex, after Lemma
`appK:closed`): `∂_z q_b = ½[(1-b)(X+Y) + 2bXY]` is real, and with `N = p ∂_z q - q ∂_z p`,
`Re N = p ∂_z q - ½[(1-X²)(1-b+bY)(A+(1-A)Y) + (1-Y²)(1-b+bX)β]`,
`Im N = -½ sin k_x sin k_y (Y - X)(1 - A - b)`, `X = cos k_x`, `Y = cos k_y`,
`β = A + (1-A)X`. So `|∂_z(q/p)|² = G/p⁴` with `G = (Re N)² + (1-X²)(1-Y²)(Y-X)²(1-A-b)²/4`.
-/

noncomputable section

namespace Qgeo

open Real

/-- `p_A` as a polynomial in `X = cos k_x`, `Y = cos k_y`. -/
def pXY (A X Y : ℝ) : ℝ := (A + 1) - A * (X + Y) - (1 - A) * X * Y

/-- `Re N` as a polynomial in `X`, `Y`. -/
def reNf (A b X Y : ℝ) : ℝ :=
  pXY A X Y * (((1 - b) * (X + Y) + 2 * b * X * Y) / 2)
    - ((1 - X ^ 2) * (1 - b + b * Y) * (A + (1 - A) * Y)
      + (1 - Y ^ 2) * (1 - b + b * X) * (A + (1 - A) * X)) / 2

/-- `G = (Re N)² + (Im N)²` as a polynomial in `X`, `Y`. -/
def Gf (A b X Y : ℝ) : ℝ :=
  reNf A b X Y ^ 2 + (1 - X ^ 2) * (1 - Y ^ 2) * ((Y - X) * (1 - A - b) / 2) ^ 2

theorem pA_eq (A x y : ℝ) : pA A x y = pXY A (cos x) (cos y) := by
  unfold pA pXY; ring

/-- Real and imaginary parts of `q_b`. -/
def qr (b x y : ℝ) : ℝ := sin x * ((1 - b) + b * cos y)
def qi (b x y : ℝ) : ℝ := sin y * ((1 - b) + b * cos x)

theorem qb_eq (b x y : ℝ) : qb b x y = (qr b x y : ℂ) + (qi b x y : ℂ) * Complex.I := by
  unfold qb qr qi; push_cast; ring

/-- Numerators of `∂_x(q/p) p²` and `∂_y(q/p) p²`, real and imaginary parts. -/
def Axf (A b x y : ℝ) : ℝ :=
  ((1 - b) * cos x + b * cos x * cos y) * pA A x y - qr b x y * (sin x * (A + (1 - A) * cos y))
def Bxf (A b x y : ℝ) : ℝ :=
  (-(b * sin y * sin x)) * pA A x y - qi b x y * (sin x * (A + (1 - A) * cos y))
def Ayf (A b x y : ℝ) : ℝ :=
  (-(b * sin x * sin y)) * pA A x y - qr b x y * (sin y * (A + (1 - A) * cos x))
def Byf (A b x y : ℝ) : ℝ :=
  ((1 - b) * cos y + b * cos y * cos x) * pA A x y - qi b x y * (sin y * (A + (1 - A) * cos x))

theorem hasDerivAt_x (A b x y : ℝ) (hp : pA A x y ≠ 0) :
    HasDerivAt (fun s => qb b s y / (pA A s y : ℂ))
      (((Axf A b x y : ℂ) + (Bxf A b x y : ℂ) * Complex.I) / (pA A x y : ℂ) ^ 2) x := by
  have hqr : HasDerivAt (fun s => qr b s y) ((1 - b) * cos x + b * cos x * cos y) x := by
    unfold qr; exact ((hasDerivAt_sin x).mul_const ((1 - b) + b * cos y)).congr_deriv (by ring)
  have hqi : HasDerivAt (fun s => qi b s y) (-(b * sin y * sin x)) x := by
    unfold qi
    exact ((((hasDerivAt_cos x).const_mul b).const_add (1 - b)).const_mul (sin y)).congr_deriv
      (by ring)
  have hp' : HasDerivAt (fun s => pA A s y) (sin x * (A + (1 - A) * cos y)) x := by
    unfold pA
    exact (((((hasDerivAt_cos x).add_const (cos y)).const_mul A).const_sub (A + 1)).sub
      (((hasDerivAt_cos x).const_mul (1 - A)).mul_const (cos y))).congr_deriv (by ring)
  have hc : HasDerivAt (fun s => (qr b s y : ℂ) + (qi b s y : ℂ) * Complex.I)
      (((1 - b) * cos x + b * cos x * cos y : ℝ) + ((-(b * sin y * sin x) : ℝ) : ℂ) * Complex.I) x :=
    hqr.ofReal_comp.add (hqi.ofReal_comp.mul_const Complex.I)
  have hd : HasDerivAt (fun s => (pA A s y : ℂ)) ((sin x * (A + (1 - A) * cos y) : ℝ) : ℂ) x :=
    hp'.ofReal_comp
  have h := hc.div hd (by exact_mod_cast hp)
  have e : (fun s => qb b s y / (pA A s y : ℂ))
      = fun s => ((qr b s y : ℂ) + (qi b s y : ℂ) * Complex.I) / (pA A s y : ℂ) := by
    funext s; rw [qb_eq]
  rw [e]
  refine h.congr_deriv ?_
  unfold Axf Bxf
  push_cast
  ring

theorem hasDerivAt_y (A b x y : ℝ) (hp : pA A x y ≠ 0) :
    HasDerivAt (fun s => qb b x s / (pA A x s : ℂ))
      (((Ayf A b x y : ℂ) + (Byf A b x y : ℂ) * Complex.I) / (pA A x y : ℂ) ^ 2) y := by
  have hqr : HasDerivAt (fun s => qr b x s) (-(b * sin x * sin y)) y := by
    unfold qr
    exact ((((hasDerivAt_cos y).const_mul b).const_add (1 - b)).const_mul (sin x)).congr_deriv
      (by ring)
  have hqi : HasDerivAt (fun s => qi b x s) ((1 - b) * cos y + b * cos y * cos x) y := by
    unfold qi; exact ((hasDerivAt_sin y).mul_const ((1 - b) + b * cos x)).congr_deriv (by ring)
  have hp' : HasDerivAt (fun s => pA A x s) (sin y * (A + (1 - A) * cos x)) y := by
    unfold pA
    exact (((((hasDerivAt_cos y).const_add (cos x)).const_mul A).const_sub (A + 1)).sub
      ((hasDerivAt_cos y).const_mul ((1 - A) * cos x))).congr_deriv (by ring)
  have hc : HasDerivAt (fun s => (qr b x s : ℂ) + (qi b x s : ℂ) * Complex.I)
      (((-(b * sin x * sin y)) : ℝ) + (((1 - b) * cos y + b * cos y * cos x : ℝ) : ℂ) * Complex.I) y :=
    hqr.ofReal_comp.add (hqi.ofReal_comp.mul_const Complex.I)
  have hd : HasDerivAt (fun s => (pA A x s : ℂ)) ((sin y * (A + (1 - A) * cos x) : ℝ) : ℂ) y :=
    hp'.ofReal_comp
  have h := hc.div hd (by exact_mod_cast hp)
  have e : (fun s => qb b x s / (pA A x s : ℂ))
      = fun s => ((qr b x s : ℂ) + (qi b x s : ℂ) * Complex.I) / (pA A x s : ℂ) := by
    funext s; rw [qb_eq]
  rw [e]
  refine h.congr_deriv ?_
  unfold Ayf Byf
  push_cast
  ring

/-- `∂_z(q/p) = ((A_x + B_y) + (B_x - A_y) i)/(2p²)`. -/
theorem dz_eq (A b x y : ℝ) (hp : pA A x y ≠ 0) :
    dz (fun x y => qb b x y / (pA A x y : ℂ)) x y
      = (((Axf A b x y + Byf A b x y : ℝ) : ℂ) + ((Bxf A b x y - Ayf A b x y : ℝ) : ℂ) * Complex.I)
        / (2 * (pA A x y : ℂ) ^ 2) := by
  unfold dz
  rw [(hasDerivAt_x A b x y hp).deriv, (hasDerivAt_y A b x y hp).deriv]
  have hp' : (pA A x y : ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp
  linear_combination (-(Byf A b x y : ℂ)) * Complex.I_sq

theorem norm_sq_div (u v p : ℝ) (hp : p ≠ 0) :
    ‖((u : ℂ) + (v : ℂ) * Complex.I) / (2 * (p : ℂ) ^ 2)‖ ^ 2 = (u ^ 2 + v ^ 2) / (4 * p ^ 4) := by
  rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_add_mul_I]
  have : ‖(2 * (p : ℂ) ^ 2)‖ = 2 * p ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_num
  rw [this]
  ring

theorem numer_eq (A b x y : ℝ) :
    (Axf A b x y + Byf A b x y) ^ 2 + (Bxf A b x y - Ayf A b x y) ^ 2
      = 4 * Gf A b (cos x) (cos y) := by
  have hx := sin_sq x
  have hy := sin_sq y
  have e1 : Axf A b x y + Byf A b x y = 2 * reNf A b (cos x) (cos y) := by
    unfold Axf Byf reNf qr qi
    rw [pA_eq]
    unfold pXY
    linear_combination (-(1 - b + b * cos y) * (A + (1 - A) * cos y)) * hx
      + (-(1 - b + b * cos x) * (A + (1 - A) * cos x)) * hy
  have e2 : Bxf A b x y - Ayf A b x y
      = -(sin x * sin y * ((cos y - cos x) * (1 - A - b))) := by
    unfold Bxf Ayf qr qi; ring
  rw [e1, e2]
  unfold Gf
  have K := ((cos y - cos x) * (1 - A - b))
  linear_combination (((cos y - cos x) * (1 - A - b)) ^ 2 * sin y ^ 2) * hx
    + (((cos y - cos x) * (1 - A - b)) ^ 2 * (1 - cos x ^ 2)) * hy

/-- **The density.** Where `p_A ≠ 0`, `|∂_z(q_b/p_A)|² = G(cos x, cos y)/p_A⁴`. -/
theorem Jdens_eq (A b x y : ℝ) (hp : pA A x y ≠ 0) :
    Jdens A b x y = Gf A b (cos x) (cos y) / pXY A (cos x) (cos y) ^ 4 := by
  unfold Jdens
  rw [dz_eq A b x y hp, norm_sq_div _ _ _ hp, numer_eq, ← pA_eq]
  field_simp

end Qgeo
