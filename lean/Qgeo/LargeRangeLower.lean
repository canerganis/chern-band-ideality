import Mathlib

/-!
# Lower bound `J_m ≥ 1` of Theorem `thm:larged`(b)

Paper: `qgeo/paper/main.tex`, statement lines 203 to 207 (Theorem `thm:larged`(b), first half:
`J_m ≥ 1`), notation line 653 and the one line proof of "(b), lower bound" line 657. That proof cites
Lemma 1 of the companion file `disp_theory.md`, which the paper does not reprove:
`∫_𝕋 ∂_z(q/p₀) d²k = -2π`, followed by Cauchy–Schwarz on a torus of area `4π²`.
Both steps are proved here.

Conventions (as in `lean/Qgeo/SymDefs.lean`, copied, not imported):
* the torus is the square `[-π, π]²` with Lebesgue measure;
* `∂_z f = (∂ₓ f - i ∂ᵧ f)/2`, `∂_z̄ f = (∂ₓ f + i ∂ᵧ f)/2`, partial derivatives are Mathlib `deriv`
  of the one variable slices;
* `p₀(x,y) = 2 - (1 + cos x)(1 + cos y)/2`;
* `Q_m` = odd complex trigonometric polynomials `Σ_{|a|,|b| ≤ m} c_{ab} e^{i(ax+by)}` with
  `∂_z q(0) = 1`, `∂_z̄ q(0) = 0`;
* `J(q) = ∫_𝕋 |∂_z(q/p₀)|²` as a lower Lebesgue integral in `[0, ∞]`, `J_m = inf_{Q_m} J`.

Main results:
* `integral_dz_eq` : for every `m` and `q ∈ Q_m`, `∂_z(q/p₀)` is Bochner integrable on the square and
  `∫ ∂_z(q/p₀) = -2π` (the inherited lemma).
* `one_le_J` : `1 ≤ J(q)` for every `q ∈ Q_m`; `one_le_Jm` : `1 ≤ J_m` (with `J_m` the infimum; that it
  is attained is not used).
* Strong forms without oddness, over `Qm0 m` = trigonometric polynomials of range `m` with
  `q(0) = 0`, `∂_z q(0) = 1`, `∂_z̄ q(0) = 0`: `integral_dz_eq_of_zero`, `one_le_J_of_zero`,
  `one_le_Jm0`. The paper forms are corollaries through `Qm_subset : Q_m ⊆ Qm0 m`.
* Helper `cs_step` : any `F` integrable on the square with `∫ F = -2π` has `∫⁻ |F|² ≥ 1`; its
  hypotheses are discharged by `integral_dz_eq_of_zero` in `one_le_J_of_zero`.
* Instances: `q1 = sin x + i sin y ∈ Q_1` (`q1_mem`, `q1_integral`, `q1_J`); the non odd
  `q2 = q1 + (1 - cos x) ∈ Qm0 1` (`q2_mem`, `q2_not_odd`, `q2_integral`, `q2_J`); `core_hyp_instance`
  for the sine sum lemmas `core_integral`, `core_J`.

Which hypotheses are used (item 3 of the brief). The range bound `m` plays no role: every theorem
holds for every `m`, and the core lemmas allow any finite set of integer frequencies (integrality is
used only for periodicity). Oddness is not needed: only its consequence `q(0) = 0` is used, and
`q2_not_odd` shows the class `Qm0` is strictly larger. The conditions `∂_z q(0) = 1` and
`∂_z̄ q(0) = 0` are used (they fix the linear part of `q` to `z`). On paper only, not proved here:
without `q(0) = 0` or without `∂_z̄ q(0) = 0` the function `∂_z(q/p₀)` is not integrable near `0`, so
statement 1 needs them; for statement 2 they are used by this proof but on paper not needed, since
without them `|∂_z(q/p₀)|²` is not integrable near `0` and `J(q) = ∞`.

Method. Split `q = O + E` into its odd part `O = Σ d_r sin(r·k)` and its even part
`E = Σ e_r (cos(r·k) - 1)` (here `q(0) = 0` is used). Odd part: with `H = O/p₀ - 2z/|z|²`
(`z = x + iy`), `H` is continuous on the closed square (it is `O(|k|)` at `0`), smooth off `0`, and
`∂_z H = ∂_z(O/p₀)` off `0`; Mathlib's divergence theorem on a rectangle
(`integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le`, exceptional set `{0}`) applied to
`(H/2, -iH/2)` turns `∫ ∂_z(O/p₀)` into boundary integrals, the `O/p₀` parts cancel by periodicity
and the `2z/|z|²` parts give `-π` twice. Even part: `|∂_z(E/p₀)| ≤ C/|k|`, which is integrable in two
dimensions (`integrableOn_ball_of_norm_le_rpow`), and `∂_z(E/p₀)` is odd, so its integral over the
symmetric square is `0`. Not in scope: attainment of `J_m`, `J_m → 1`.
-/

noncomputable section

namespace Qgeo.LargeRangeLower

open Complex MeasureTheory Set Filter Topology
open scoped ENNReal Real

/-! ## Definitions -/

/-- The fundamental square `[-π, π]²` of `𝕋²`. -/
def square : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (-π) π

/-- `∂_z f = (∂ₓ f - i ∂ᵧ f)/2`. -/
def dz (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (deriv (fun s => f s y) x - I * deriv (fun s => f x s) y) / 2

/-- `∂_z̄ f = (∂ₓ f + i ∂ᵧ f)/2`. -/
def dzb (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (deriv (fun s => f s y) x + I * deriv (fun s => f x s) y) / 2

/-- `p₀(x,y) = 2 - (1 + cos x)(1 + cos y)/2`. -/
def p0 (x y : ℝ) : ℝ := 2 - (1 + Real.cos x) * (1 + Real.cos y) / 2

/-- The integer box `|a|, |b| ≤ m`. -/
def box (m : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m

/-- `q` is a complex trigonometric polynomial of range `m`. -/
def RangeM (m : ℕ) (q : ℝ → ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ,
    q x y = ∑ a ∈ Finset.Icc (-(m : ℤ)) m, ∑ b ∈ Finset.Icc (-(m : ℤ)) m,
      c a b * Complex.exp (I * ((a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ)))

/-- The admissible class `Q_m` (paper line 653). -/
def Qm (m : ℕ) : Set (ℝ → ℝ → ℂ) :=
  {q | RangeM m q ∧ (∀ x y, q (-x) (-y) = -q x y) ∧ dz q 0 0 = 1 ∧ dzb q 0 0 = 0}

/-- `J(q) = ∫_𝕋 |∂_z(q/p₀)|²`, with values in `[0, ∞]`. -/
def J (q : ℝ → ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ k in square, ENNReal.ofReal (‖dz (fun x y => q x y / (p0 x y : ℂ)) k.1 k.2‖ ^ 2)

/-- `J_m = inf_{q ∈ Q_m} J(q)`. -/
def Jm (m : ℕ) : ℝ≥0∞ := ⨅ q ∈ Qm m, J q

/-! ## Sine sums and their derivatives -/

/-- `Σ_{r ∈ s} d_r sin(r₁ x + r₂ y)`. -/
def SP (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ r ∈ s, d r * (Real.sin ((r.1 : ℝ) * x + (r.2 : ℝ) * y) : ℂ)

def SPx (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) * (Real.cos ((r.1 : ℝ) * x + (r.2 : ℝ) * y) : ℂ)

def SPy (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) * (Real.cos ((r.1 : ℝ) * x + (r.2 : ℝ) * y) : ℂ)

/-- `∂_z` of the sine sum. -/
def Dq (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ := (SPx s d x y - I * SPy s d x y) / 2

def Px (x y : ℝ) : ℝ := Real.sin x * (1 + Real.cos y) / 2
def Py (x y : ℝ) : ℝ := (1 + Real.cos x) * Real.sin y / 2

/-- `∂_z p₀`. -/
def Dp (x y : ℝ) : ℂ := ((Px x y : ℂ) - I * (Py x y : ℂ)) / 2

def zc (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
def zb (x y : ℝ) : ℂ := (x : ℂ) - (y : ℂ) * I

def rho (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

/-- The partial derivatives of `q/p₀` off the zero set of `p₀`. -/
def Fx (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  (SPx s d x y * (p0 x y : ℂ) - SP s d x y * (Px x y : ℂ)) / (p0 x y : ℂ) ^ 2
def Fy (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  (SPy s d x y * (p0 x y : ℂ) - SP s d x y * (Py x y : ℂ)) / (p0 x y : ℂ) ^ 2

/-- The explicit formula for `∂_z(q/p₀)`. -/
def DF (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ := (Fx s d x y - I * Fy s d x y) / 2

def num (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  Dq s d x y * (p0 x y : ℂ) - SP s d x y * Dp x y

/-- `H = q/p₀ - 2z/|z|²`. -/
def H (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (k : ℝ × ℝ) : ℂ :=
  SP s d k.1 k.2 / (p0 k.1 k.2 : ℂ) - 2 * zc k.1 k.2 / ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ)

def fH (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (k : ℝ × ℝ) : ℂ := H s d k * (1 / 2)
def gH (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) (k : ℝ × ℝ) : ℂ := H s d k * (-I / 2)

def Sx (x y : ℝ) : ℂ :=
  (2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * zc x y * (2 * (x : ℂ))) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ^ 2
def Sy (x y : ℝ) : ℂ :=
  (2 * I * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * zc x y * (2 * (y : ℂ))) /
    ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ^ 2

def wt (r : ℤ × ℤ) : ℝ := |(r.1 : ℝ)| + |(r.2 : ℝ)|
def K1 (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) : ℝ := ∑ r ∈ s, ‖d r‖ * wt r ^ 3 / 4
def K2 (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) : ℝ := ∑ r ∈ s, ‖d r‖ * wt r ^ 3 / 6
def Kn (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) : ℝ := 4 + K1 s d / 2 + K2 s d

lemma K1_nonneg (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) : 0 ≤ K1 s d :=
  Finset.sum_nonneg fun r _ => by unfold wt; positivity
lemma K2_nonneg (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) : 0 ≤ K2 s d :=
  Finset.sum_nonneg fun r _ => by unfold wt; positivity
lemma Kn_nonneg (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ) : 0 ≤ Kn s d := by
  unfold Kn; linarith [K1_nonneg s d, K2_nonneg s d]

/-! ## One variable bounds -/

lemma cos_quad (t : ℝ) : 0 ≤ Real.cos t - 1 + t ^ 2 / 2 ∧ Real.cos t - 1 + t ^ 2 / 2 ≤ t ^ 4 := by
  refine ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := t)], ?_⟩
  rcases le_or_gt |t| 1 with h | h
  · have h1 := (abs_le.mp (Real.cos_bound h)).2
    have h4 : |t| ^ 4 = t ^ 4 := by
      rw [← abs_pow]; exact abs_of_nonneg (by positivity)
    rw [h4] at h1
    have : 0 ≤ t ^ 4 := by positivity
    linarith
  · have h2 : 1 < t ^ 2 := by
      have : 1 < |t| ^ 2 := by nlinarith [abs_nonneg t]
      rwa [sq_abs] at this
    have h3 : t ^ 2 ≤ t ^ 4 := by
      nlinarith [mul_nonneg (sq_nonneg t) (le_of_lt (sub_pos.mpr h2))]
    nlinarith [Real.cos_le_one t]

lemma sin_cube (t : ℝ) : |Real.sin t - t| ≤ |t| ^ 3 / 6 := by
  rw [abs_sub_comm]; exact Real.abs_sub_sin_le t

lemma one_sub_cos_le (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

lemma one_sub_cos_nonneg (t : ℝ) : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]

lemma one_sub_cos_le_two (t : ℝ) : 1 - Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]

lemma one_sub_cos_lower {t : ℝ} (ht : |t| ≤ π) : 2 / π ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by
  linarith [Real.cos_le_one_sub_mul_cos_sq ht]

/-! ## `ρ = |k|` -/

lemma rho_nonneg (x y : ℝ) : 0 ≤ rho x y := Real.sqrt_nonneg _

lemma rho_sq (x y : ℝ) : rho x y ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)

lemma abs_le_rho_x (x y : ℝ) : |x| ≤ rho x y := Real.abs_le_sqrt (by nlinarith [sq_nonneg y])

lemma abs_le_rho_y (x y : ℝ) : |y| ≤ rho x y := Real.abs_le_sqrt (by nlinarith [sq_nonneg x])

lemma zc_norm (x y : ℝ) : ‖zc x y‖ = rho x y := by
  unfold zc rho; exact Complex.norm_add_mul_I x y

lemma normAB (a b : ℝ) : ‖(a : ℂ) - I * (b : ℂ)‖ ≤ |a| + |b| := by
  calc ‖(a : ℂ) - I * (b : ℂ)‖ ≤ ‖(a : ℂ)‖ + ‖I * (b : ℂ)‖ := norm_sub_le _ _
    _ = |a| + |b| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]

lemma theta_bound (r : ℤ × ℤ) (x y : ℝ) :
    |(r.1 : ℝ) * x + (r.2 : ℝ) * y| ≤ wt r * rho x y := by
  calc |(r.1 : ℝ) * x + (r.2 : ℝ) * y| ≤ |(r.1 : ℝ) * x| + |(r.2 : ℝ) * y| := abs_add_le _ _
    _ = |(r.1 : ℝ)| * |x| + |(r.2 : ℝ)| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |(r.1 : ℝ)| * rho x y + |(r.2 : ℝ)| * rho x y := by
      gcongr
      · exact abs_le_rho_x x y
      · exact abs_le_rho_y x y
    _ = wt r * rho x y := by unfold wt; ring

/-! ## Bounds on `p₀` -/

lemma p0_eq (x y : ℝ) : p0 x y =
    (1 - Real.cos x) + (1 - Real.cos y) - (1 - Real.cos x) * (1 - Real.cos y) / 2 := by
  unfold p0; ring

lemma p0_nonneg (x y : ℝ) : 0 ≤ p0 x y := by
  rw [p0_eq]
  have hu := one_sub_cos_nonneg x; have hv := one_sub_cos_nonneg y
  have hu2 := one_sub_cos_le_two x
  nlinarith [mul_le_mul_of_nonneg_right hu2 hv]

lemma p0_le (x y : ℝ) : p0 x y ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [p0_eq]
  have hu := one_sub_cos_nonneg x; have hv := one_sub_cos_nonneg y
  have h1 := one_sub_cos_le x; have h2 := one_sub_cos_le y
  nlinarith [mul_nonneg hu hv]

lemma p0_lower {x y : ℝ} (hx : |x| ≤ π) (hy : |y| ≤ π) : (x ^ 2 + y ^ 2) / π ^ 2 ≤ p0 x y := by
  rw [p0_eq]
  have hu := one_sub_cos_nonneg x; have hv := one_sub_cos_nonneg y
  have hu2 := one_sub_cos_le_two x; have hv2 := one_sub_cos_le_two y
  have h1 := one_sub_cos_lower hx; have h2 := one_sub_cos_lower hy
  have e : (x ^ 2 + y ^ 2) / π ^ 2 = (2 / π ^ 2 * x ^ 2 + 2 / π ^ 2 * y ^ 2) / 2 := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hu2 hv, mul_le_mul_of_nonneg_left hv2 hu]

lemma p0_sub_bound (x y : ℝ) : |p0 x y - (x ^ 2 + y ^ 2) / 2| ≤ 3 * rho x y ^ 4 := by
  have hr : rho x y ^ 4 = (x ^ 2 + y ^ 2) ^ 2 := by rw [← rho_sq]; ring
  rw [hr, p0_eq]
  have ha := cos_quad x; have hb := cos_quad y
  have hu := one_sub_cos_nonneg x; have hv := one_sub_cos_nonneg y
  have hu1 := one_sub_cos_le x; have hv1 := one_sub_cos_le y
  have huv : (1 - Real.cos x) * (1 - Real.cos y) ≤ x ^ 2 / 2 * (y ^ 2 / 2) :=
    mul_le_mul hu1 hv1 hv (by positivity)
  have huv0 : 0 ≤ (1 - Real.cos x) * (1 - Real.cos y) := mul_nonneg hu hv
  have hxy : 0 ≤ x ^ 2 * y ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

lemma p0_pi_x (y : ℝ) : p0 π y = 2 := by unfold p0; rw [Real.cos_pi]; ring
lemma p0_negpi_x (y : ℝ) : p0 (-π) y = 2 := by unfold p0; rw [Real.cos_neg, Real.cos_pi]; ring
lemma p0_pi_y (x : ℝ) : p0 x π = 2 := by unfold p0; rw [Real.cos_pi]; ring
lemma p0_negpi_y (x : ℝ) : p0 x (-π) = 2 := by unfold p0; rw [Real.cos_neg, Real.cos_pi]; ring

/-! ## `∂_z p₀` -/

lemma Px_sub (x y : ℝ) : |Px x y - x| ≤ rho x y ^ 3 / 2 := by
  have h1 := sin_cube x
  have hc1 := Real.cos_le_one y; have hc2 := Real.neg_one_le_cos y
  have hv := one_sub_cos_le y
  have hx := abs_le_rho_x x y; have hy := abs_le_rho_y x y; have hρ := rho_nonneg x y
  have e : Px x y - x =
      (Real.sin x - x) * ((1 + Real.cos y) / 2) - x * ((1 - Real.cos y) / 2) := by
    unfold Px; ring
  rw [e]
  have h2 : |(Real.sin x - x) * ((1 + Real.cos y) / 2)| ≤ |x| ^ 3 / 6 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (1 + Real.cos y) / 2)]
    calc |Real.sin x - x| * ((1 + Real.cos y) / 2) ≤ |x| ^ 3 / 6 * 1 :=
          mul_le_mul h1 (by linarith) (by linarith) (by positivity)
      _ = |x| ^ 3 / 6 := by ring
  have h3 : |x * ((1 - Real.cos y) / 2)| ≤ |x| * (y ^ 2 / 4) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (1 - Real.cos y) / 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)
  have h4 : |x| ^ 3 ≤ rho x y ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
  have h5 : |x| * y ^ 2 ≤ rho x y ^ 3 := by
    have : y ^ 2 ≤ rho x y ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    calc |x| * y ^ 2 ≤ rho x y * rho x y ^ 2 := mul_le_mul hx this (sq_nonneg y) hρ
      _ = rho x y ^ 3 := by ring
  have h6 := abs_sub ((Real.sin x - x) * ((1 + Real.cos y) / 2)) (x * ((1 - Real.cos y) / 2))
  have h7 : 0 ≤ rho x y ^ 3 := by positivity
  linarith

lemma Py_sub (x y : ℝ) : |Py x y - y| ≤ rho x y ^ 3 / 2 := by
  have h1 := sin_cube y
  have hc1 := Real.cos_le_one x; have hc2 := Real.neg_one_le_cos x
  have hv := one_sub_cos_le x
  have hx := abs_le_rho_x x y; have hy := abs_le_rho_y x y; have hρ := rho_nonneg x y
  have e : Py x y - y =
      (Real.sin y - y) * ((1 + Real.cos x) / 2) - y * ((1 - Real.cos x) / 2) := by
    unfold Py; ring
  rw [e]
  have h2 : |(Real.sin y - y) * ((1 + Real.cos x) / 2)| ≤ |y| ^ 3 / 6 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (1 + Real.cos x) / 2)]
    calc |Real.sin y - y| * ((1 + Real.cos x) / 2) ≤ |y| ^ 3 / 6 * 1 :=
          mul_le_mul h1 (by linarith) (by linarith) (by positivity)
      _ = |y| ^ 3 / 6 := by ring
  have h3 : |y * ((1 - Real.cos x) / 2)| ≤ |y| * (x ^ 2 / 4) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (1 - Real.cos x) / 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg y)
  have h4 : |y| ^ 3 ≤ rho x y ^ 3 := pow_le_pow_left₀ (abs_nonneg y) hy 3
  have h5 : |y| * x ^ 2 ≤ rho x y ^ 3 := by
    have : x ^ 2 ≤ rho x y ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    calc |y| * x ^ 2 ≤ rho x y * rho x y ^ 2 := mul_le_mul hy this (sq_nonneg x) hρ
      _ = rho x y ^ 3 := by ring
  have h6 := abs_sub ((Real.sin y - y) * ((1 + Real.cos x) / 2)) (y * ((1 - Real.cos x) / 2))
  have h7 : 0 ≤ rho x y ^ 3 := by positivity
  linarith

lemma Px_abs (x y : ℝ) : |Px x y| ≤ |x| := by
  have hc1 := Real.cos_le_one y; have hc2 := Real.neg_one_le_cos y
  have e : Px x y = Real.sin x * ((1 + Real.cos y) / 2) := by unfold Px; ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (1 + Real.cos y) / 2)]
  calc |Real.sin x| * ((1 + Real.cos y) / 2) ≤ |x| * 1 :=
        mul_le_mul Real.abs_sin_le_abs (by linarith) (by linarith) (abs_nonneg x)
    _ = |x| := mul_one _

lemma Py_abs (x y : ℝ) : |Py x y| ≤ |y| := by
  have hc1 := Real.cos_le_one x; have hc2 := Real.neg_one_le_cos x
  have e : Py x y = Real.sin y * ((1 + Real.cos x) / 2) := by unfold Py; ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (1 + Real.cos x) / 2)]
  calc |Real.sin y| * ((1 + Real.cos x) / 2) ≤ |y| * 1 :=
        mul_le_mul Real.abs_sin_le_abs (by linarith) (by linarith) (abs_nonneg y)
    _ = |y| := mul_one _

lemma Dp_sub_norm (x y : ℝ) : ‖Dp x y - zb x y / 2‖ ≤ rho x y ^ 3 / 2 := by
  have e : Dp x y - zb x y / 2 =
      (((Px x y - x) / 2 : ℝ) : ℂ) - I * (((Py x y - y) / 2 : ℝ) : ℂ) := by
    unfold Dp zb; push_cast; ring
  rw [e]
  refine (normAB _ _).trans ?_
  rw [abs_div, abs_div, abs_two]
  linarith [Px_sub x y, Py_sub x y]

lemma Dp_norm (x y : ℝ) : ‖Dp x y‖ ≤ rho x y := by
  have e : Dp x y = ((Px x y / 2 : ℝ) : ℂ) - I * ((Py x y / 2 : ℝ) : ℂ) := by
    unfold Dp; push_cast; ring
  rw [e]
  refine (normAB _ _).trans ?_
  rw [abs_div, abs_div, abs_two]
  linarith [Px_abs x y, Py_abs x y, abs_le_rho_x x y, abs_le_rho_y x y]

/-! ## The sine sum near `0` -/

section SineSum

variable (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ)

lemma SP_sub_eq (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) (x y : ℝ) :
    SP s d x y - zc x y = ∑ r ∈ s, d r *
      ((Real.sin ((r.1 : ℝ) * x + (r.2 : ℝ) * y) - ((r.1 : ℝ) * x + (r.2 : ℝ) * y) : ℝ) : ℂ) := by
  have hz : zc x y = ∑ r ∈ s, d r * ((((r.1 : ℝ) * x + (r.2 : ℝ) * y : ℝ)) : ℂ) := by
    have : ∑ r ∈ s, d r * ((((r.1 : ℝ) * x + (r.2 : ℝ) * y : ℝ)) : ℂ) =
        (∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ)) * x + (∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ)) * y := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast; ring
    rw [this, hα, hβ]; unfold zc; ring
  rw [hz]; unfold SP
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast; ring

lemma SP_sub_norm (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) (x y : ℝ) :
    ‖SP s d x y - zc x y‖ ≤ K2 s d * rho x y ^ 3 := by
  rw [SP_sub_eq s d hα hβ x y]
  calc _ ≤ ∑ r ∈ s, ‖d r‖ * (wt r ^ 3 / 6 * rho x y ^ 3) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        calc _ ≤ |(r.1 : ℝ) * x + (r.2 : ℝ) * y| ^ 3 / 6 := sin_cube _
          _ ≤ (wt r * rho x y) ^ 3 / 6 := by
            gcongr; exact theta_bound r x y
          _ = wt r ^ 3 / 6 * rho x y ^ 3 := by ring
    _ = K2 s d * rho x y ^ 3 := by
      unfold K2; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring

lemma Dq_sub_eq (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) (x y : ℝ) :
    Dq s d x y - 1 = ∑ r ∈ s, d r * (((r.1 : ℝ) : ℂ) - I * ((r.2 : ℝ) : ℂ)) *
      (((Real.cos ((r.1 : ℝ) * x + (r.2 : ℝ) * y) - 1) / 2 : ℝ) : ℂ) := by
  have h1 : ∑ r ∈ s, d r * (((r.1 : ℝ) : ℂ) - I * ((r.2 : ℝ) : ℂ)) = 2 := by
    have : ∑ r ∈ s, d r * (((r.1 : ℝ) : ℂ) - I * ((r.2 : ℝ) : ℂ)) =
        (∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ)) - I * ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [this, hα, hβ]
    linear_combination (-1 : ℂ) * I_sq
  have h2 : Dq s d x y - 1 =
      Dq s d x y - (∑ r ∈ s, d r * (((r.1 : ℝ) : ℂ) - I * ((r.2 : ℝ) : ℂ))) / 2 := by
    rw [h1]; norm_num
  rw [h2]; unfold Dq SPx SPy
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast; ring

lemma Dq_sub_norm (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) (x y : ℝ) :
    ‖Dq s d x y - 1‖ ≤ K1 s d * rho x y ^ 2 := by
  rw [Dq_sub_eq s d hα hβ x y]
  calc _ ≤ ∑ r ∈ s, ‖d r‖ * wt r * ((wt r * rho x y) ^ 2 / 4) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hθ := theta_bound r x y
        set θ := (r.1 : ℝ) * x + (r.2 : ℝ) * y
        have hsq : θ ^ 2 ≤ (wt r * rho x y) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
        have hc : |(Real.cos θ - 1) / 2| ≤ (wt r * rho x y) ^ 2 / 4 := by
          rw [abs_le]
          constructor <;> nlinarith [one_sub_cos_le θ, Real.cos_le_one θ]
        have hab : ‖((r.1 : ℝ) : ℂ) - I * ((r.2 : ℝ) : ℂ)‖ ≤ wt r := by
          unfold wt; exact normAB _ _
        have hw : 0 ≤ wt r := by unfold wt; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hab (norm_nonneg _)) hc (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) hw)
    _ = K1 s d * rho x y ^ 2 := by
      unfold K1; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring

lemma num_eq (x y : ℝ) : num s d x y =
    ((p0 x y - (x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ) + (Dq s d x y - 1) * (p0 x y : ℂ)
      - zc x y * (Dp x y - zb x y / 2) - (SP s d x y - zc x y) * Dp x y := by
  unfold num zc zb; push_cast
  linear_combination ((y : ℂ) ^ 2 / 2) * I_sq

lemma num_bound (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) (x y : ℝ) :
    ‖num s d x y‖ ≤ Kn s d * rho x y ^ 4 := by
  rw [num_eq]
  have hρ := rho_nonneg x y
  have hρ2 := rho_sq x y
  have e3 : ‖((p0 x y - (x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ)‖ ≤ 3 * rho x y ^ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact p0_sub_bound x y
  have hP : ‖(p0 x y : ℂ)‖ ≤ rho x y ^ 2 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p0_nonneg x y), hρ2]
    exact p0_le x y
  have e1 : ‖(Dq s d x y - 1) * (p0 x y : ℂ)‖ ≤ K1 s d * rho x y ^ 2 * (rho x y ^ 2 / 2) := by
    rw [norm_mul]
    exact mul_le_mul (Dq_sub_norm s d hα hβ x y) hP (norm_nonneg _)
      (mul_nonneg (K1_nonneg s d) (by positivity))
  have e4 : ‖zc x y * (Dp x y - zb x y / 2)‖ ≤ rho x y * (rho x y ^ 3 / 2) := by
    rw [norm_mul, zc_norm]
    exact mul_le_mul_of_nonneg_left (Dp_sub_norm x y) hρ
  have e2 : ‖(SP s d x y - zc x y) * Dp x y‖ ≤ K2 s d * rho x y ^ 3 * rho x y := by
    rw [norm_mul]
    exact mul_le_mul (SP_sub_norm s d hα hβ x y) (Dp_norm x y) (norm_nonneg _)
      (mul_nonneg (K2_nonneg s d) (by positivity))
  set a := ((p0 x y - (x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ)
  set b := (Dq s d x y - 1) * (p0 x y : ℂ)
  set c := zc x y * (Dp x y - zb x y / 2)
  set e := (SP s d x y - zc x y) * Dp x y
  have t1 := norm_sub_le (a + b - c) e
  have t2 := norm_sub_le (a + b) c
  have t3 := norm_add_le a b
  have hK1 := K1_nonneg s d
  have h4 : 0 ≤ rho x y ^ 4 := by positivity
  unfold Kn
  nlinarith

/-! ## Derivatives of the slices -/

lemma hasDerivAt_SP_x (x y : ℝ) : HasDerivAt (fun t => SP s d t y) (SPx s d x y) x := by
  unfold SP SPx
  apply HasDerivAt.fun_sum
  intro r _
  have h1 : HasDerivAt (fun t : ℝ => (r.1 : ℝ) * t + (r.2 : ℝ) * y) (r.1 : ℝ) x :=
    (((hasDerivAt_id' x).const_mul (r.1 : ℝ)).add_const ((r.2 : ℝ) * y)).congr_deriv (mul_one _)
  have h2 := ((Real.hasDerivAt_sin ((r.1 : ℝ) * x + (r.2 : ℝ) * y)).comp x h1).ofReal_comp
  exact (h2.const_mul (d r)).congr_deriv (by push_cast; ring)

lemma hasDerivAt_SP_y (x y : ℝ) : HasDerivAt (fun t => SP s d x t) (SPy s d x y) y := by
  unfold SP SPy
  apply HasDerivAt.fun_sum
  intro r _
  have h1 : HasDerivAt (fun t : ℝ => (r.1 : ℝ) * x + (r.2 : ℝ) * t) (r.2 : ℝ) y :=
    (((hasDerivAt_id' y).const_mul (r.2 : ℝ)).const_add ((r.1 : ℝ) * x)).congr_deriv (mul_one _)
  have h2 := ((Real.hasDerivAt_sin ((r.1 : ℝ) * x + (r.2 : ℝ) * y)).comp y h1).ofReal_comp
  exact (h2.const_mul (d r)).congr_deriv (by push_cast; ring)

end SineSum

lemma hasDerivAt_p0_x (x y : ℝ) : HasDerivAt (fun t => p0 t y) (Px x y) x := by
  unfold p0 Px
  have := ((((Real.hasDerivAt_cos x).const_add 1).mul_const (1 + Real.cos y)).div_const 2).const_sub 2
  exact this.congr_deriv (by ring)

lemma hasDerivAt_p0_y (x y : ℝ) : HasDerivAt (fun t => p0 x t) (Py x y) y := by
  unfold p0 Py
  have := ((((Real.hasDerivAt_cos y).const_add 1).const_mul (1 + Real.cos x)).div_const 2).const_sub 2
  exact this.congr_deriv (by ring)

section Main

variable (s : Finset (ℤ × ℤ)) (d : ℤ × ℤ → ℂ)

lemma hasDerivAt_F_x (x y : ℝ) (hp : p0 x y ≠ 0) :
    HasDerivAt (fun t => SP s d t y / (p0 t y : ℂ)) (Fx s d x y) x :=
  (hasDerivAt_SP_x s d x y).div (hasDerivAt_p0_x x y).ofReal_comp (Complex.ofReal_ne_zero.mpr hp)

lemma hasDerivAt_F_y (x y : ℝ) (hp : p0 x y ≠ 0) :
    HasDerivAt (fun t => SP s d x t / (p0 x t : ℂ)) (Fy s d x y) y :=
  (hasDerivAt_SP_y s d x y).div (hasDerivAt_p0_y x y).ofReal_comp (Complex.ofReal_ne_zero.mpr hp)

lemma dz_eq_DF (x y : ℝ) (hp : p0 x y ≠ 0) :
    dz (fun x y => SP s d x y / (p0 x y : ℂ)) x y = DF s d x y := by
  simp only [dz, DF]
  rw [(hasDerivAt_F_x s d x y hp).deriv, (hasDerivAt_F_y s d x y hp).deriv]

lemma DF_eq_num (x y : ℝ) : DF s d x y = num s d x y / (p0 x y : ℂ) ^ 2 := by
  unfold DF Fx Fy num Dq Dp; ring

lemma DF_bound (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) {x y : ℝ} (hx : |x| ≤ π) (hy : |y| ≤ π) :
    ‖DF s d x y‖ ≤ Kn s d * π ^ 4 := by
  rw [DF_eq_num]
  by_cases hp : p0 x y = 0
  · rw [hp]; simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, norm_zero]
    exact mul_nonneg (Kn_nonneg s d) (by positivity)
  · have hp0 : 0 < p0 x y := lt_of_le_of_ne (p0_nonneg x y) (Ne.symm hp)
    have hlow := p0_lower hx hy
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0,
      div_le_iff₀ (by positivity)]
    have h2 : rho x y ^ 2 ≤ π ^ 2 * p0 x y := by
      rw [rho_sq]
      rw [div_le_iff₀ (by positivity)] at hlow
      linarith
    have h4 : rho x y ^ 4 ≤ π ^ 4 * p0 x y ^ 2 := by
      calc rho x y ^ 4 = (rho x y ^ 2) ^ 2 := by ring
        _ ≤ (π ^ 2 * p0 x y) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = π ^ 4 * p0 x y ^ 2 := by ring
    calc ‖num s d x y‖ ≤ Kn s d * rho x y ^ 4 := num_bound s d hα hβ x y
      _ ≤ Kn s d * (π ^ 4 * p0 x y ^ 2) := mul_le_mul_of_nonneg_left h4 (Kn_nonneg s d)
      _ = Kn s d * π ^ 4 * p0 x y ^ 2 := by ring

lemma H_zero : H s d 0 = 0 := by
  norm_num [H, p0, zc]

lemma H_bound (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) {x y : ℝ} (hx : |x| ≤ π) (hy : |y| ≤ π) :
    ‖H s d (x, y)‖ ≤ (K2 s d + 6) * π ^ 2 * rho x y := by
  have hρ := rho_nonneg x y
  have hK := K2_nonneg s d
  by_cases h0 : x ^ 2 + y ^ 2 = 0
  · have hx0 : x = 0 := by
      have : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact (pow_eq_zero_iff two_ne_zero).mp this
    subst hx0; subst hy0
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, H_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) hρ
  · have hR : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hlow := p0_lower hx hy
    have hp : 0 < p0 x y := lt_of_lt_of_le (by positivity) hlow
    have hρ2 := rho_sq x y
    have hPc : (p0 x y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hRc : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hexp : H s d (x, y) = ((SP s d x y - zc x y) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)
        - zc x y * ((2 * (p0 x y - (x ^ 2 + y ^ 2) / 2) : ℝ) : ℂ)) /
          ((p0 x y : ℂ) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) := by
      simp only [H]
      rw [div_sub_div _ _ hPc hRc]
      push_cast; ring
    rw [hexp, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hR, div_le_iff₀ (by positivity)]
    have hn1 : ‖(SP s d x y - zc x y) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)‖ ≤
        K2 s d * rho x y ^ 3 * rho x y ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, ← hρ2]
      exact mul_le_mul_of_nonneg_right (SP_sub_norm s d hα hβ x y) (by positivity)
    have hn2 : ‖zc x y * ((2 * (p0 x y - (x ^ 2 + y ^ 2) / 2) : ℝ) : ℂ)‖ ≤
        rho x y * (6 * rho x y ^ 4) := by
      rw [norm_mul, zc_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (by linarith [p0_sub_bound x y]) hρ
    have h2 : rho x y ^ 2 ≤ π ^ 2 * p0 x y := by
      rw [rho_sq]
      rw [div_le_iff₀ (by positivity)] at hlow
      linarith
    have h3 : 0 ≤ rho x y ^ 3 := by positivity
    have hsub := norm_sub_le ((SP s d x y - zc x y) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ))
      (zc x y * ((2 * (p0 x y - (x ^ 2 + y ^ 2) / 2) : ℝ) : ℂ))
    have key : (K2 s d + 6) * rho x y ^ 5 ≤
        (K2 s d + 6) * π ^ 2 * rho x y * (p0 x y * (x ^ 2 + y ^ 2)) := by
      rw [← hρ2]
      have : rho x y ^ 5 ≤ π ^ 2 * rho x y * (p0 x y * rho x y ^ 2) := by
        have := mul_le_mul_of_nonneg_left h2 h3
        nlinarith
      have h6 : 0 ≤ K2 s d + 6 := by linarith
      nlinarith
    nlinarith

/-! ## Two variable differentiability -/

lemma diff_ofReal {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun k => (f k : ℂ)) := fun k => by
  have := (Complex.ofRealCLM.differentiableAt (x := f k)).comp k (hf k)
  simpa [Function.comp_def] using this

lemma dAt_ofReal {f : ℝ × ℝ → ℝ} {k : ℝ × ℝ} (hf : DifferentiableAt ℝ f k) :
    DifferentiableAt ℝ (fun k => (f k : ℂ)) k := by
  have := (Complex.ofRealCLM.differentiableAt (x := f k)).comp k hf
  simpa [Function.comp_def] using this

lemma p0_diff : Differentiable ℝ (fun k : ℝ × ℝ => p0 k.1 k.2) := by
  unfold p0; fun_prop

lemma SP_diff : Differentiable ℝ (fun k : ℝ × ℝ => SP s d k.1 k.2) := by
  unfold SP
  apply Differentiable.fun_sum
  intro r _
  exact (diff_ofReal (by fun_prop)).const_mul (d r)

lemma p0c_diff : Differentiable ℝ (fun k : ℝ × ℝ => (p0 k.1 k.2 : ℂ)) :=
  diff_ofReal (by unfold p0; fun_prop)

lemma zc_diff : Differentiable ℝ (fun k : ℝ × ℝ => zc k.1 k.2) := by
  unfold zc
  exact (diff_ofReal differentiable_fst).add ((diff_ofReal differentiable_snd).mul_const I)

lemma Rc_diff : Differentiable ℝ (fun k : ℝ × ℝ => ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ)) :=
  diff_ofReal (by fun_prop)

lemma H_diff (k : ℝ × ℝ) (hp : p0 k.1 k.2 ≠ 0) (hR : k.1 ^ 2 + k.2 ^ 2 ≠ 0) :
    DifferentiableAt ℝ (H s d) k := by
  have hp' : DifferentiableAt ℝ (fun k : ℝ × ℝ => (p0 k.1 k.2)⁻¹) k := (p0_diff k).inv hp
  have hR' : DifferentiableAt ℝ (fun k : ℝ × ℝ => (k.1 ^ 2 + k.2 ^ 2)⁻¹) k :=
    ((by fun_prop : Differentiable ℝ fun k : ℝ × ℝ => k.1 ^ 2 + k.2 ^ 2) k).inv hR
  have h1 : DifferentiableAt ℝ
      (fun k : ℝ × ℝ => SP s d k.1 k.2 * (((p0 k.1 k.2)⁻¹ : ℝ) : ℂ)) k :=
    (SP_diff s d k).mul (dAt_ofReal hp')
  have h2 : DifferentiableAt ℝ
      (fun k : ℝ × ℝ => 2 * zc k.1 k.2 * (((k.1 ^ 2 + k.2 ^ 2)⁻¹ : ℝ) : ℂ)) k :=
    ((zc_diff k).const_mul (2 : ℂ)).mul (dAt_ofReal hR')
  have e : H s d = fun k : ℝ × ℝ => SP s d k.1 k.2 * (((p0 k.1 k.2)⁻¹ : ℝ) : ℂ)
      - 2 * zc k.1 k.2 * (((k.1 ^ 2 + k.2 ^ 2)⁻¹ : ℝ) : ℂ) := by
    funext k; simp only [H, Complex.ofReal_inv, div_eq_mul_inv]
  rw [e]; exact h1.sub h2

lemma hasDerivAt_H_x (x y : ℝ) (hp : p0 x y ≠ 0) (hR : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun t => H s d (t, y)) (Fx s d x y - Sx x y) x := by
  have hz : HasDerivAt (fun t : ℝ => zc t y) 1 x := by
    unfold zc
    exact (((hasDerivAt_id' x).ofReal_comp).add_const ((y : ℂ) * I)).congr_deriv (by simp)
  have hR' : HasDerivAt (fun t : ℝ => ((t ^ 2 + y ^ 2 : ℝ) : ℂ)) ((2 * x : ℝ) : ℂ) x := by
    have : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    exact this.ofReal_comp
  have hS := (hz.const_mul (2 : ℂ)).div hR' (Complex.ofReal_ne_zero.mpr hR)
  have hF := hasDerivAt_F_x s d x y hp
  exact (hF.sub hS).congr_deriv (by unfold Sx; push_cast; ring)

lemma hasDerivAt_H_y (x y : ℝ) (hp : p0 x y ≠ 0) (hR : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun t => H s d (x, t)) (Fy s d x y - Sy x y) y := by
  have hz : HasDerivAt (fun t : ℝ => zc x t) I y := by
    unfold zc
    exact ((((hasDerivAt_id' y).ofReal_comp).mul_const I).const_add (x : ℂ)).congr_deriv
      (by simp)
  have hR' : HasDerivAt (fun t : ℝ => ((x ^ 2 + t ^ 2 : ℝ) : ℂ)) ((2 * y : ℝ) : ℂ) y := by
    have : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    exact this.ofReal_comp
  have hS := (hz.const_mul (2 : ℂ)).div hR' (Complex.ofReal_ne_zero.mpr hR)
  have hF := hasDerivAt_F_y s d x y hp
  exact (hF.sub hS).congr_deriv (by unfold Sy; push_cast; ring)

lemma S_comb (x y : ℝ) : Sx x y - I * Sy x y = 0 := by
  have hN : (2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * ((x : ℂ) + (y : ℂ) * I) * (2 * (x : ℂ)))
      - I * (2 * I * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * ((x : ℂ) + (y : ℂ) * I) * (2 * (y : ℂ)))
      = 0 := by
    linear_combination (2 * (y : ℂ) ^ 2 - 2 * (x : ℂ) ^ 2) * I_sq
  calc Sx x y - I * Sy x y =
      ((2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * ((x : ℂ) + (y : ℂ) * I) * (2 * (x : ℂ)))
      - I * (2 * I * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * ((x : ℂ) + (y : ℂ) * I) * (2 * (y : ℂ))))
        / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ^ 2 := by unfold Sx Sy zc; ring
    _ = 0 := by rw [hN, zero_div]

lemma slice_x {φ : ℝ × ℝ → ℂ} {x y : ℝ} (h : DifferentiableAt ℝ φ (x, y)) :
    HasDerivAt (fun t => φ (t, y)) (fderiv ℝ φ (x, y) (1, 0)) x := by
  have h2 : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact h.hasFDerivAt.comp_hasDerivAt x h2

lemma slice_y {φ : ℝ × ℝ → ℂ} {x y : ℝ} (h : DifferentiableAt ℝ φ (x, y)) :
    HasDerivAt (fun t => φ (x, t)) (fderiv ℝ φ (x, y) (0, 1)) y := by
  have h2 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact h.hasFDerivAt.comp_hasDerivAt y h2

lemma integrand_eq (x y : ℝ) (hp : p0 x y ≠ 0) (hR : x ^ 2 + y ^ 2 ≠ 0) :
    fderiv ℝ (fH s d) (x, y) (1, 0) + fderiv ℝ (gH s d) (x, y) (0, 1) = DF s d x y := by
  have hd := H_diff s d (x, y) hp hR
  have hfd : DifferentiableAt ℝ (fH s d) (x, y) := hd.mul_const (1 / 2 : ℂ)
  have hgd : DifferentiableAt ℝ (gH s d) (x, y) := hd.mul_const (-I / 2)
  have e1 := (slice_x hfd).unique ((hasDerivAt_H_x s d x y hp hR).mul_const (1 / 2 : ℂ))
  have e2 := (slice_y hgd).unique ((hasDerivAt_H_y s d x y hp hR).mul_const (-I / 2))
  rw [e1, e2]; unfold DF
  linear_combination (-1 / 2 : ℂ) * S_comb x y

/-! ## Periodicity and boundary terms -/

lemma SP_per_x (y : ℝ) : SP s d π y = SP s d (-π) y := by
  unfold SP
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (r.1 : ℝ) * π + (r.2 : ℝ) * y =
      ((r.1 : ℝ) * (-π) + (r.2 : ℝ) * y) + (r.1 : ℤ) * (2 * π) by ring,
    Real.sin_add_int_mul_two_pi]

lemma SP_per_y (x : ℝ) : SP s d x π = SP s d x (-π) := by
  unfold SP
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (r.1 : ℝ) * x + (r.2 : ℝ) * π =
      ((r.1 : ℝ) * x + (r.2 : ℝ) * (-π)) + (r.2 : ℤ) * (2 * π) by ring,
    Real.sin_add_int_mul_two_pi]

lemma f_bdry (y : ℝ) :
    fH s d (π, y) - fH s d (-π, y) = ((-(2 * π) * (π ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ) := by
  simp only [fH, H]
  rw [SP_per_x, p0_pi_x, p0_negpi_x]
  unfold zc
  push_cast
  ring

lemma g_bdry (x : ℝ) :
    gH s d (x, π) - gH s d (x, -π) = ((-(2 * π) * (π ^ 2 + x ^ 2)⁻¹ : ℝ) : ℂ) := by
  simp only [gH, H]
  rw [SP_per_y, p0_pi_y, p0_negpi_y]
  unfold zc
  push_cast
  linear_combination ((2 * (π : ℂ)) * ((π : ℂ) ^ 2 + (x : ℂ) ^ 2)⁻¹) * I_sq

lemma int_inv : ∫ t in (-π)..π, (π ^ 2 + t ^ 2)⁻¹ = 1 / 2 := by
  rw [integral_inv_sq_add_sq Real.pi_ne_zero, div_self Real.pi_ne_zero, neg_div,
    div_self Real.pi_ne_zero, Real.arctan_neg, Real.arctan_one]
  rw [show π⁻¹ * (π / 4 - -(π / 4)) = (π * π⁻¹) / 2 by ring, mul_inv_cancel₀ Real.pi_ne_zero]

lemma cont_x_line (c : ℝ) (hp : ∀ y : ℝ, p0 c y ≠ 0) (hR : ∀ y : ℝ, c ^ 2 + y ^ 2 ≠ 0) :
    Continuous (fun y : ℝ => H s d (c, y)) :=
  continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (g := H s d) (f := fun t : ℝ => (c, t)) (x := y)
      ((H_diff s d (c, y) (hp y) (hR y)).continuousAt) (by fun_prop)

lemma cont_y_line (c : ℝ) (hp : ∀ x : ℝ, p0 x c ≠ 0) (hR : ∀ x : ℝ, x ^ 2 + c ^ 2 ≠ 0) :
    Continuous (fun x : ℝ => H s d (x, c)) :=
  continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := H s d) (f := fun t : ℝ => (t, c)) (x := x)
      ((H_diff s d (x, c) (hp x) (hR x)).continuousAt) (by fun_prop)

lemma bdry_f : (∫ y in (-π)..π, fH s d (π, y)) - (∫ y in (-π)..π, fH s d (-π, y)) = -(π : ℂ) := by
  have c1 : Continuous (fun y => fH s d (π, y)) :=
    (cont_x_line s d π (fun y => by rw [p0_pi_x]; norm_num) (fun y => by positivity)).mul
      continuous_const
  have c2 : Continuous (fun y => fH s d (-π, y)) :=
    (cont_x_line s d (-π) (fun y => by rw [p0_negpi_x]; norm_num)
      (fun y => by rw [neg_sq]; positivity)).mul continuous_const
  rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr (g := fun y => ((-(2 * π) * (π ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ))
    (fun y _ => f_bdry s d y)]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, int_inv]
  push_cast; ring

lemma bdry_g : (∫ x in (-π)..π, gH s d (x, π)) - (∫ x in (-π)..π, gH s d (x, -π)) = -(π : ℂ) := by
  have c1 : Continuous (fun x => gH s d (x, π)) :=
    (cont_y_line s d π (fun x => by rw [p0_pi_y]; norm_num)
      (fun x => by positivity)).mul continuous_const
  have c2 : Continuous (fun x => gH s d (x, -π)) :=
    (cont_y_line s d (-π) (fun x => by rw [p0_negpi_y]; norm_num)
      (fun x => by rw [neg_sq]; positivity)).mul continuous_const
  rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr (g := fun x => ((-(2 * π) * (π ^ 2 + x ^ 2)⁻¹ : ℝ) : ℂ))
    (fun x _ => g_bdry s d x)]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, int_inv]
  push_cast; ring

/-! ## Measure theoretic assembly -/

lemma measurableSet_square : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc

lemma measure_square_ne_top : (volume : Measure (ℝ × ℝ)) square ≠ ∞ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

lemma ae_ne_zero : ∀ᵐ k ∂(volume : Measure (ℝ × ℝ)), k ≠ 0 := by
  have h : (volume : Measure (ℝ × ℝ)) {0} = 0 := by
    rw [← Prod.mk_zero_zero, ← Set.singleton_prod_singleton, Measure.volume_eq_prod,
      Measure.prod_prod]
    simp
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact h

lemma mem_square_abs {k : ℝ × ℝ} (hk : k ∈ square) : |k.1| ≤ π ∧ |k.2| ≤ π :=
  ⟨abs_le.mpr hk.1, abs_le.mpr hk.2⟩

lemma pos_of_mem (k : ℝ × ℝ) (hk : k ∈ square) (hk0 : k ≠ 0) :
    0 < k.1 ^ 2 + k.2 ^ 2 ∧ 0 < p0 k.1 k.2 := by
  have hR : 0 < k.1 ^ 2 + k.2 ^ 2 := by
    rcases lt_or_eq_of_le (add_nonneg (sq_nonneg k.1) (sq_nonneg k.2)) with h | h
    · exact h
    · exfalso; apply hk0
      have h1 : k.1 ^ 2 = 0 := by linarith [sq_nonneg k.1, sq_nonneg k.2]
      have h2 : k.2 ^ 2 = 0 := by linarith [sq_nonneg k.1, sq_nonneg k.2]
      exact Prod.ext (by simpa using (pow_eq_zero_iff two_ne_zero).mp h1)
        (by simpa using (pow_eq_zero_iff two_ne_zero).mp h2)
  refine ⟨hR, lt_of_lt_of_le (by positivity) (p0_lower (mem_square_abs hk).1 (mem_square_abs hk).2)⟩

lemma DF_measurable : Measurable (fun k : ℝ × ℝ => DF s d k.1 k.2) := by
  have h1 : Continuous (fun k : ℝ × ℝ => num s d k.1 k.2) := by
    unfold num Dq Dp SPx SPy SP Px Py p0; fun_prop
  have h2 : Continuous (fun k : ℝ × ℝ => ((p0 k.1 k.2 : ℝ) : ℂ) ^ 2) := by
    unfold p0; fun_prop
  have : (fun k : ℝ × ℝ => DF s d k.1 k.2) =
      fun k => num s d k.1 k.2 * (((p0 k.1 k.2 : ℝ) : ℂ) ^ 2)⁻¹ := by
    funext k; rw [DF_eq_num, div_eq_mul_inv]
  rw [this]; exact h1.measurable.mul h2.measurable.inv

lemma H_continuousOn (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) : ContinuousOn (H s d) square := by
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0
    rw [ContinuousWithinAt, H_zero]
    have hb : ∀ᶠ k in 𝓝[square] (0 : ℝ × ℝ), ‖H s d k‖ ≤ (K2 s d + 6) * π ^ 2 * rho k.1 k.2 :=
      eventually_nhdsWithin_of_forall fun k hk =>
        H_bound s d hα hβ (mem_square_abs hk).1 (mem_square_abs hk).2
    have hc : Continuous (fun k : ℝ × ℝ => (K2 s d + 6) * π ^ 2 * rho k.1 k.2) := by
      unfold rho; fun_prop
    have ht := (hc.continuousWithinAt (s := square) (x := 0)).tendsto
    simp only [Prod.fst_zero, Prod.snd_zero, rho, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_zero, mul_zero] at ht
    exact squeeze_zero_norm' hb ht
  · have hp := pos_of_mem k hk hk0
    exact (H_diff s d k hp.2.ne' hp.1.ne').continuousAt.continuousWithinAt

/-- The inherited lemma for sine sums: `∂_z(q/p₀)` is integrable on the square and
`∫ ∂_z(q/p₀) = -2π`. Hypotheses `hα`, `hβ` say `∂ₓ q(0) = 1`, `∂ᵧ q(0) = i`, that is
`∂_z q(0) = 1`, `∂_z̄ q(0) = 0` (paper line 653); `s` is any finite set of integer frequencies. -/
theorem core_integral (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) :
    IntegrableOn (fun k : ℝ × ℝ => dz (fun x y => SP s d x y / (p0 x y : ℂ)) k.1 k.2) square ∧
      ∫ k in square, dz (fun x y => SP s d x y / (p0 x y : ℂ)) k.1 k.2 = -(2 * π) := by
  have hDFint : IntegrableOn (fun k : ℝ × ℝ => DF s d k.1 k.2) square := by
    refine Measure.integrableOn_of_bounded (M := Kn s d * π ^ 4) measure_square_ne_top
      (DF_measurable s d).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_square).2 (Eventually.of_forall fun k hk =>
      DF_bound s d hα hβ (mem_square_abs hk).1 (mem_square_abs hk).2)
  have hdzDF : ∀ᵐ k ∂(volume : Measure (ℝ × ℝ)), k ∈ square →
      dz (fun x y => SP s d x y / (p0 x y : ℂ)) k.1 k.2 = DF s d k.1 k.2 :=
    ae_ne_zero.mono fun k hk0 hk => dz_eq_DF s d k.1 k.2 (pos_of_mem k hk hk0).2.ne'
  have hDFfd : ∀ᵐ k ∂(volume : Measure (ℝ × ℝ)), k ∈ square →
      DF s d k.1 k.2 = fderiv ℝ (fH s d) k (1, 0) + fderiv ℝ (gH s d) k (0, 1) :=
    ae_ne_zero.mono fun k hk0 hk =>
      (integrand_eq s d k.1 k.2 (pos_of_mem k hk hk0).2.ne' (pos_of_mem k hk hk0).1.ne').symm
  have hint : IntegrableOn (fun k : ℝ × ℝ => dz (fun x y => SP s d x y / (p0 x y : ℂ)) k.1 k.2)
      square :=
    hDFint.congr_fun_ae ((ae_restrict_iff' measurableSet_square).2
      (hdzDF.mono fun k hk hks => (hk hks).symm))
  refine ⟨hint, ?_⟩
  have hle : ((-π, -π) : ℝ × ℝ) ≤ (π, π) :=
    Prod.mk_le_mk.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsq : square = Icc ((-π, -π) : ℝ × ℝ) (π, π) := Set.Icc_prod_Icc _ _ _ _
  have hHc := H_continuousOn s d hα hβ
  have hfc : ContinuousOn (fH s d) (Icc ((-π, -π) : ℝ × ℝ) (π, π)) := by
    rw [← hsq]; exact hHc.mul continuousOn_const
  have hgc : ContinuousOn (gH s d) (Icc ((-π, -π) : ℝ × ℝ) (π, π)) := by
    rw [← hsq]; exact hHc.mul continuousOn_const
  have hmem : ∀ k ∈ Ioo ((-π, -π) : ℝ × ℝ).1 (π, π).1 ×ˢ Ioo ((-π, -π) : ℝ × ℝ).2 (π, π).2 \ {0},
      k ∈ square ∧ k ≠ 0 := fun k hk =>
    ⟨⟨Ioo_subset_Icc_self hk.1.1, Ioo_subset_Icc_self hk.1.2⟩, hk.2⟩
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le (fH s d) (gH s d)
    (fderiv ℝ (fH s d)) (fderiv ℝ (gH s d)) ((-π, -π)) (π, π) hle {0} (Set.countable_singleton 0)
    hfc hgc
    (fun k hk => by
      obtain ⟨hks, hk0⟩ := hmem k hk
      have hp := pos_of_mem k hks hk0
      exact (show DifferentiableAt ℝ (fH s d) k from
        (H_diff s d k hp.2.ne' hp.1.ne').mul_const (1 / 2 : ℂ)).hasFDerivAt)
    (fun k hk => by
      obtain ⟨hks, hk0⟩ := hmem k hk
      have hp := pos_of_mem k hks hk0
      exact (show DifferentiableAt ℝ (gH s d) k from
        (H_diff s d k hp.2.ne' hp.1.ne').mul_const (-I / 2)).hasFDerivAt)
    (by
      rw [← hsq]
      exact hDFint.congr_fun_ae ((ae_restrict_iff' measurableSet_square).2 hDFfd))
  rw [← hsq] at hdiv
  calc ∫ k in square, dz (fun x y => SP s d x y / (p0 x y : ℂ)) k.1 k.2
      = ∫ k in square, DF s d k.1 k.2 := setIntegral_congr_ae measurableSet_square hdzDF
    _ = ∫ k in square, (fderiv ℝ (fH s d) k (1, 0) + fderiv ℝ (gH s d) k (0, 1)) :=
        setIntegral_congr_ae measurableSet_square hDFfd
    _ = (((∫ x in (-π)..π, gH s d (x, π)) - ∫ x in (-π)..π, gH s d (x, -π)) +
          ∫ y in (-π)..π, fH s d (π, y)) - ∫ y in (-π)..π, fH s d (-π, y) := hdiv
    _ = -(2 * π) := by
        linear_combination bdry_g s d + bdry_f s d

/-- Cauchy–Schwarz step (paper line 657): if `F` is integrable on the square (area `4π²`) and
`∫ F = -2π`, then `1 ≤ ∫⁻ |F|²`. Proved with `|F|² + t² ≥ 2t|F|`, `t = 1/2π`, so that the value
`∞` is covered. -/
lemma cs_step (F : ℝ × ℝ → ℂ) (hint : IntegrableOn F square)
    (heq : ∫ k in square, F k = -(2 * π)) :
    1 ≤ ∫⁻ k in square, ENNReal.ofReal (‖F k‖ ^ 2) := by
  set t : ℝ := 1 / (2 * π) with ht
  have htpos : 0 < t := by positivity
  have hnorm : 2 * π ≤ ∫ k in square, ‖F k‖ := by
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict square) F
    have h2 : ‖∫ k in square, F k‖ = 2 * π := by
      rw [heq, show (-(2 * (π : ℂ))) = ((-(2 * π) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hint2 : Integrable (fun k => 2 * t * ‖F k‖) (volume.restrict square) :=
    hint.norm.const_mul (2 * t)
  have hlow : ENNReal.ofReal 2 ≤ ∫⁻ k in square, ENNReal.ofReal (2 * t * ‖F k‖) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun k => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    calc (2 : ℝ) = 2 * t * (2 * π) := by rw [ht]; field_simp
      _ ≤ 2 * t * ∫ k in square, ‖F k‖ := mul_le_mul_of_nonneg_left hnorm (by positivity)
  have hpt : ∀ k, ENNReal.ofReal (2 * t * ‖F k‖) ≤
      ENNReal.ofReal (‖F k‖ ^ 2) + ENNReal.ofReal (t ^ 2) := by
    intro k
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (‖F k‖ - t)]
  have hvol : ∫⁻ _ in square, ENNReal.ofReal (t ^ 2) = 1 := by
    rw [setLIntegral_const, square, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith [Real.pi_pos] : (0 : ℝ) ≤ π - -π),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ t ^ 2)]
    rw [show t ^ 2 * ((π - -π) * (π - -π)) = 1 by rw [ht]; field_simp; ring]
    exact ENNReal.ofReal_one
  have hmono : ∫⁻ k in square, ENNReal.ofReal (2 * t * ‖F k‖) ≤
      (∫⁻ k in square, ENNReal.ofReal (‖F k‖ ^ 2)) + 1 := by
    calc _ ≤ ∫⁻ k in square, (ENNReal.ofReal (‖F k‖ ^ 2) + ENNReal.ofReal (t ^ 2)) :=
          lintegral_mono hpt
      _ = _ := by rw [lintegral_add_right _ measurable_const, hvol]
  have h2 : (1 : ℝ≥0∞) + 1 ≤ (∫⁻ k in square, ENNReal.ofReal (‖F k‖ ^ 2)) + 1 := by
    rw [one_add_one_eq_two]
    have := hlow.trans hmono
    simpa using this
  exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top h2

/-- The Cauchy–Schwarz step for sine sums. -/
theorem core_J (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) :
    1 ≤ ∫⁻ k in square,
      ENNReal.ofReal (‖dz (fun x y => SP s d x y / (p0 x y : ℂ)) k.1 k.2‖ ^ 2) :=
  cs_step _ (core_integral s d hα hβ).1 (core_integral s d hα hβ).2

end Main

/-! ## Dropping oddness: the even part -/

/-- `Σ_{r ∈ s} e_r (cos(r₁ x + r₂ y) - 1)`. -/
def CP (s : Finset (ℤ × ℤ)) (e : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ r ∈ s, e r * ((Real.cos ((r.1 : ℝ) * x + (r.2 : ℝ) * y) - 1 : ℝ) : ℂ)

def CPx (s : Finset (ℤ × ℤ)) (e : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ r ∈ s, e r * ((-((r.1 : ℝ) * Real.sin ((r.1 : ℝ) * x + (r.2 : ℝ) * y)) : ℝ) : ℂ)

def CPy (s : Finset (ℤ × ℤ)) (e : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ r ∈ s, e r * ((-((r.2 : ℝ) * Real.sin ((r.1 : ℝ) * x + (r.2 : ℝ) * y)) : ℝ) : ℂ)

def DC (s : Finset (ℤ × ℤ)) (e : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ := (CPx s e x y - I * CPy s e x y) / 2

def Gx (s : Finset (ℤ × ℤ)) (e : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  (CPx s e x y * (p0 x y : ℂ) - CP s e x y * (Px x y : ℂ)) / (p0 x y : ℂ) ^ 2
def Gy (s : Finset (ℤ × ℤ)) (e : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  (CPy s e x y * (p0 x y : ℂ) - CP s e x y * (Py x y : ℂ)) / (p0 x y : ℂ) ^ 2

/-- The explicit formula for `∂_z(E/p₀)`, `E` the even part. -/
def DG (s : Finset (ℤ × ℤ)) (e : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ := (Gx s e x y - I * Gy s e x y) / 2

def numG (s : Finset (ℤ × ℤ)) (e : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  DC s e x y * (p0 x y : ℂ) - CP s e x y * Dp x y

def Lc (s : Finset (ℤ × ℤ)) (e : ℤ × ℤ → ℂ) : ℝ := ∑ r ∈ s, ‖e r‖ * wt r ^ 2 / 2

section Even

variable (s : Finset (ℤ × ℤ)) (e : ℤ × ℤ → ℂ)

lemma Lc_nonneg : 0 ≤ Lc s e := Finset.sum_nonneg fun r _ => by unfold wt; positivity

lemma hasDerivAt_CP_x (x y : ℝ) : HasDerivAt (fun t => CP s e t y) (CPx s e x y) x := by
  unfold CP CPx
  apply HasDerivAt.fun_sum
  intro r _
  have h1 : HasDerivAt (fun t : ℝ => (r.1 : ℝ) * t + (r.2 : ℝ) * y) (r.1 : ℝ) x :=
    (((hasDerivAt_id' x).const_mul (r.1 : ℝ)).add_const ((r.2 : ℝ) * y)).congr_deriv (mul_one _)
  have h2 := (((Real.hasDerivAt_cos ((r.1 : ℝ) * x + (r.2 : ℝ) * y)).comp x h1).sub_const
    1).ofReal_comp
  exact (h2.const_mul (e r)).congr_deriv (by push_cast; ring)

lemma hasDerivAt_CP_y (x y : ℝ) : HasDerivAt (fun t => CP s e x t) (CPy s e x y) y := by
  unfold CP CPy
  apply HasDerivAt.fun_sum
  intro r _
  have h1 : HasDerivAt (fun t : ℝ => (r.1 : ℝ) * x + (r.2 : ℝ) * t) (r.2 : ℝ) y :=
    (((hasDerivAt_id' y).const_mul (r.2 : ℝ)).const_add ((r.1 : ℝ) * x)).congr_deriv (mul_one _)
  have h2 := (((Real.hasDerivAt_cos ((r.1 : ℝ) * x + (r.2 : ℝ) * y)).comp y h1).sub_const
    1).ofReal_comp
  exact (h2.const_mul (e r)).congr_deriv (by push_cast; ring)

lemma DG_eq_numG (x y : ℝ) : DG s e x y = numG s e x y / (p0 x y : ℂ) ^ 2 := by
  unfold DG Gx Gy numG DC Dp; ring

lemma P_norm_le (x y : ℝ) : ‖(p0 x y : ℂ)‖ ≤ rho x y ^ 2 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p0_nonneg x y), rho_sq]
  exact p0_le x y

lemma CP_norm (x y : ℝ) : ‖CP s e x y‖ ≤ Lc s e * rho x y ^ 2 := by
  unfold CP
  calc _ ≤ ∑ r ∈ s, ‖e r‖ * (wt r ^ 2 / 2 * rho x y ^ 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hθ := theta_bound r x y
        set θ := (r.1 : ℝ) * x + (r.2 : ℝ) * y
        have hsq : θ ^ 2 ≤ (wt r * rho x y) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
        rw [abs_le]
        constructor <;> nlinarith [one_sub_cos_le θ, Real.cos_le_one θ, sq_nonneg (wt r * rho x y)]
    _ = Lc s e * rho x y ^ 2 := by
      unfold Lc; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring

lemma DC_eq (x y : ℝ) : DC s e x y = ∑ r ∈ s, e r * (((r.1 : ℝ) : ℂ) - I * ((r.2 : ℝ) : ℂ)) *
    ((-(Real.sin ((r.1 : ℝ) * x + (r.2 : ℝ) * y)) / 2 : ℝ) : ℂ) := by
  unfold DC CPx CPy
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast; ring

lemma DC_norm (x y : ℝ) : ‖DC s e x y‖ ≤ Lc s e * rho x y := by
  rw [DC_eq]
  calc _ ≤ ∑ r ∈ s, ‖e r‖ * wt r * (wt r * rho x y / 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hab : ‖((r.1 : ℝ) : ℂ) - I * ((r.2 : ℝ) : ℂ)‖ ≤ wt r := by
          unfold wt; exact normAB _ _
        have hw : 0 ≤ wt r := by unfold wt; positivity
        have hs : |-(Real.sin ((r.1 : ℝ) * x + (r.2 : ℝ) * y)) / 2| ≤ wt r * rho x y / 2 := by
          rw [abs_div, abs_neg, abs_two]
          have h1 := Real.abs_sin_le_abs (x := (r.1 : ℝ) * x + (r.2 : ℝ) * y)
          have h2 := theta_bound r x y
          linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left hab (norm_nonneg _)) hs (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) hw)
    _ = Lc s e * rho x y := by
      unfold Lc; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring

lemma numG_bound (x y : ℝ) : ‖numG s e x y‖ ≤ 2 * Lc s e * rho x y ^ 3 := by
  unfold numG
  have hρ := rho_nonneg x y
  have hL := Lc_nonneg s e
  have h1 : ‖DC s e x y * (p0 x y : ℂ)‖ ≤ Lc s e * rho x y * (rho x y ^ 2 / 2) := by
    rw [norm_mul]
    exact mul_le_mul (DC_norm s e x y) (P_norm_le x y) (norm_nonneg _) (mul_nonneg hL hρ)
  have h2 : ‖CP s e x y * Dp x y‖ ≤ Lc s e * rho x y ^ 2 * rho x y := by
    rw [norm_mul]
    exact mul_le_mul (CP_norm s e x y) (Dp_norm x y) (norm_nonneg _) (mul_nonneg hL (sq_nonneg _))
  have h3 := norm_sub_le (DC s e x y * (p0 x y : ℂ)) (CP s e x y * Dp x y)
  have h4 : 0 ≤ Lc s e * rho x y ^ 3 := mul_nonneg hL (pow_nonneg hρ 3)
  nlinarith

lemma DG_bound {x y : ℝ} (hx : |x| ≤ π) (hy : |y| ≤ π) :
    ‖DG s e x y‖ ≤ 2 * Lc s e * π ^ 4 * ‖((x, y) : ℝ × ℝ)‖ ^ (-1 : ℝ) := by
  have hL := Lc_nonneg s e
  have hC : 0 ≤ 2 * Lc s e * π ^ 4 := mul_nonneg (mul_nonneg zero_le_two hL) (by positivity)
  rw [DG_eq_numG]
  by_cases hp : p0 x y = 0
  · rw [hp]; simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  · have hp0 : 0 < p0 x y := lt_of_le_of_ne (p0_nonneg x y) (Ne.symm hp)
    have hlow := p0_lower hx hy
    have h2 : rho x y ^ 2 ≤ π ^ 2 * p0 x y := by
      rw [rho_sq]
      rw [div_le_iff₀ (by positivity)] at hlow
      linarith
    have h4 : rho x y ^ 4 ≤ π ^ 4 * p0 x y ^ 2 := by
      calc rho x y ^ 4 = (rho x y ^ 2) ^ 2 := by ring
        _ ≤ (π ^ 2 * p0 x y) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = π ^ 4 * p0 x y ^ 2 := by ring
    have hkn : ‖((x, y) : ℝ × ℝ)‖ ≤ rho x y :=
      norm_prod_le_iff.mpr ⟨by rw [Real.norm_eq_abs]; exact abs_le_rho_x x y,
        by rw [Real.norm_eq_abs]; exact abs_le_rho_y x y⟩
    have hkpos : 0 < ‖((x, y) : ℝ × ℝ)‖ := by
      rw [norm_pos_iff]
      intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h
      apply hp; norm_num [p0]
    rw [Real.rpow_neg_one, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp0, div_le_iff₀ (by positivity)]
    have key : ‖numG s e x y‖ * ‖((x, y) : ℝ × ℝ)‖ ≤ 2 * Lc s e * π ^ 4 * p0 x y ^ 2 :=
      calc ‖numG s e x y‖ * ‖((x, y) : ℝ × ℝ)‖ ≤ (2 * Lc s e * rho x y ^ 3) * rho x y :=
            mul_le_mul (numG_bound s e x y) hkn (norm_nonneg _)
              (mul_nonneg (mul_nonneg zero_le_two hL) (pow_nonneg (rho_nonneg x y) 3))
        _ = 2 * Lc s e * rho x y ^ 4 := by ring
        _ ≤ 2 * Lc s e * (π ^ 4 * p0 x y ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (mul_nonneg zero_le_two hL)
        _ = 2 * Lc s e * π ^ 4 * p0 x y ^ 2 := by ring
    calc ‖numG s e x y‖ = ‖numG s e x y‖ * ‖((x, y) : ℝ × ℝ)‖ * ‖((x, y) : ℝ × ℝ)‖⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hkpos.ne', mul_one]
      _ ≤ 2 * Lc s e * π ^ 4 * p0 x y ^ 2 * ‖((x, y) : ℝ × ℝ)‖⁻¹ :=
          mul_le_mul_of_nonneg_right key (inv_nonneg.mpr (norm_nonneg _))
      _ = 2 * Lc s e * π ^ 4 * ‖((x, y) : ℝ × ℝ)‖⁻¹ * p0 x y ^ 2 := by ring

lemma DG_measurable : Measurable (fun k : ℝ × ℝ => DG s e k.1 k.2) := by
  have h1 : Continuous (fun k : ℝ × ℝ => numG s e k.1 k.2) := by
    unfold numG DC Dp CPx CPy CP Px Py p0; fun_prop
  have h2 : Continuous (fun k : ℝ × ℝ => ((p0 k.1 k.2 : ℝ) : ℂ) ^ 2) := by
    unfold p0; fun_prop
  have : (fun k : ℝ × ℝ => DG s e k.1 k.2) =
      fun k => numG s e k.1 k.2 * (((p0 k.1 k.2 : ℝ) : ℂ) ^ 2)⁻¹ := by
    funext k; rw [DG_eq_numG, div_eq_mul_inv]
  rw [this]; exact h1.measurable.mul h2.measurable.inv

/-- `∂_z(E/p₀)` is `O(1/|k|)`, hence integrable on the square (here the oddness of `q` is not
needed; Mathlib's `integrableOn_ball_of_norm_le_rpow` with exponent `1 < 2`). -/
lemma DG_integrableOn : IntegrableOn (fun k : ℝ × ℝ => DG s e k.1 k.2) square := by
  set G := fun k : ℝ × ℝ => DG s e k.1 k.2 with hG
  have hL := Lc_nonneg s e
  have hC : 0 ≤ 2 * Lc s e * π ^ 4 := mul_nonneg (mul_nonneg zero_le_two hL) (by positivity)
  have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have hball : IntegrableOn (square.indicator G) (Metric.ball (0 : ℝ × ℝ) (2 * π)) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (α := 1) (C := 2 * Lc s e * π ^ 4)
      (by rw [hfr]; norm_num) (by rw [hfr]; norm_num) ?_
      ((DG_measurable s e).indicator measurableSet_square).aestronglyMeasurable
    refine Eventually.of_forall fun k => ?_
    by_cases hk : k ∈ square
    · rw [Set.indicator_of_mem hk]
      exact DG_bound s e (mem_square_abs hk).1 (mem_square_abs hk).2
    · rw [Set.indicator_of_notMem hk, norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  have hsub : square ⊆ Metric.ball (0 : ℝ × ℝ) (2 * π) := fun k hk => by
    rw [mem_ball_zero_iff]
    have : ‖k‖ ≤ π := norm_prod_le_iff.mpr
      ⟨by rw [Real.norm_eq_abs]; exact (mem_square_abs hk).1,
        by rw [Real.norm_eq_abs]; exact (mem_square_abs hk).2⟩
    linarith [Real.pi_pos]
  exact (hball.mono_set hsub).congr_fun (fun k hk => Set.indicator_of_mem hk G)
    measurableSet_square

lemma theta_neg (r : ℤ × ℤ) (x y : ℝ) :
    (r.1 : ℝ) * -x + (r.2 : ℝ) * -y = -((r.1 : ℝ) * x + (r.2 : ℝ) * y) := by ring

lemma CP_neg (x y : ℝ) : CP s e (-x) (-y) = CP s e x y := by
  unfold CP
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [theta_neg, Real.cos_neg]

lemma CPx_neg (x y : ℝ) : CPx s e (-x) (-y) = -CPx s e x y := by
  unfold CPx
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [theta_neg, Real.sin_neg]; push_cast; ring

lemma CPy_neg (x y : ℝ) : CPy s e (-x) (-y) = -CPy s e x y := by
  unfold CPy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [theta_neg, Real.sin_neg]; push_cast; ring

lemma Px_neg (x y : ℝ) : Px (-x) (-y) = -Px x y := by
  unfold Px; rw [Real.sin_neg, Real.cos_neg]; ring

lemma Py_neg (x y : ℝ) : Py (-x) (-y) = -Py x y := by
  unfold Py; rw [Real.sin_neg, Real.cos_neg]; ring

lemma p0_neg (x y : ℝ) : p0 (-x) (-y) = p0 x y := by
  unfold p0; rw [Real.cos_neg, Real.cos_neg]

lemma DG_neg (x y : ℝ) : DG s e (-x) (-y) = -DG s e x y := by
  unfold DG Gx Gy
  rw [CP_neg, CPx_neg, CPy_neg, Px_neg, Py_neg, p0_neg]
  push_cast; ring

/-- `∫_𝕋 ∂_z(E/p₀) = 0`: the integrand is odd and the square is symmetric. -/
lemma DG_integral_zero : ∫ k in square, DG s e k.1 k.2 = 0 := by
  set G := fun k : ℝ × ℝ => DG s e k.1 k.2 with hG
  have hneg_mem : ∀ k : ℝ × ℝ, -k ∈ square ↔ k ∈ square := by
    intro k
    simp only [square, Set.mem_prod, Set.mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hodd : ∀ k, square.indicator G (-k) = -square.indicator G k := by
    intro k
    by_cases hk : k ∈ square
    · rw [Set.indicator_of_mem ((hneg_mem k).2 hk), Set.indicator_of_mem hk]
      exact DG_neg s e k.1 k.2
    · rw [Set.indicator_of_notMem (fun h => hk ((hneg_mem k).1 h)), Set.indicator_of_notMem hk,
        neg_zero]
  have h1 := integral_neg_eq_self (square.indicator G) (volume : Measure (ℝ × ℝ))
  simp only [hodd, integral_neg] at h1
  rw [← integral_indicator measurableSet_square]
  linear_combination (-1 / 2 : ℂ) * h1

end Even

section General

variable (s : Finset (ℤ × ℤ)) (d e : ℤ × ℤ → ℂ)

lemma dz_sum_eq (x y : ℝ) (hp : p0 x y ≠ 0) :
    dz (fun x y => (SP s d x y + CP s e x y) / (p0 x y : ℂ)) x y = DF s d x y + DG s e x y := by
  have hx : HasDerivAt (fun t => (SP s d t y + CP s e t y) / (p0 t y : ℂ))
      (((SPx s d x y + CPx s e x y) * (p0 x y : ℂ) - (SP s d x y + CP s e x y) * (Px x y : ℂ))
        / (p0 x y : ℂ) ^ 2) x :=
    ((hasDerivAt_SP_x s d x y).add (hasDerivAt_CP_x s e x y)).div
      (hasDerivAt_p0_x x y).ofReal_comp (Complex.ofReal_ne_zero.mpr hp)
  have hy : HasDerivAt (fun t => (SP s d x t + CP s e x t) / (p0 x t : ℂ))
      (((SPy s d x y + CPy s e x y) * (p0 x y : ℂ) - (SP s d x y + CP s e x y) * (Py x y : ℂ))
        / (p0 x y : ℂ) ^ 2) y :=
    ((hasDerivAt_SP_y s d x y).add (hasDerivAt_CP_y s e x y)).div
      (hasDerivAt_p0_y x y).ofReal_comp (Complex.ofReal_ne_zero.mpr hp)
  simp only [dz]
  rw [hx.deriv, hy.deriv]
  unfold DF DG Fx Fy Gx Gy; ring

/-- The inherited lemma without oddness: for `q = (odd sine sum) + (even cosine sum vanishing at
`0`)`, i.e. any trigonometric polynomial with `q(0) = 0`, `∂_z q(0) = 1`, `∂_z̄ q(0) = 0`. -/
theorem core_integral_gen (hα : ∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ) = 1)
    (hβ : ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ) = I) :
    IntegrableOn (fun k : ℝ × ℝ =>
        dz (fun x y => (SP s d x y + CP s e x y) / (p0 x y : ℂ)) k.1 k.2) square ∧
      ∫ k in square, dz (fun x y => (SP s d x y + CP s e x y) / (p0 x y : ℂ)) k.1 k.2
        = -(2 * π) := by
  obtain ⟨hint, heq⟩ := core_integral s d hα hβ
  have hG := DG_integrableOn s e
  have hdzDF : ∀ᵐ k ∂(volume : Measure (ℝ × ℝ)), k ∈ square →
      dz (fun x y => SP s d x y / (p0 x y : ℂ)) k.1 k.2 = DF s d k.1 k.2 :=
    ae_ne_zero.mono fun k hk0 hk => dz_eq_DF s d k.1 k.2 (pos_of_mem k hk hk0).2.ne'
  have hae : ∀ᵐ k ∂(volume : Measure (ℝ × ℝ)), k ∈ square →
      dz (fun x y => (SP s d x y + CP s e x y) / (p0 x y : ℂ)) k.1 k.2
        = DF s d k.1 k.2 + DG s e k.1 k.2 :=
    ae_ne_zero.mono fun k hk0 hk => dz_sum_eq s d e k.1 k.2 (pos_of_mem k hk hk0).2.ne'
  have hDF : IntegrableOn (fun k : ℝ × ℝ => DF s d k.1 k.2) square :=
    hint.congr_fun_ae ((ae_restrict_iff' measurableSet_square).2 hdzDF)
  have hsum : IntegrableOn (fun k : ℝ × ℝ => DF s d k.1 k.2 + DG s e k.1 k.2) square :=
    hDF.add hG
  refine ⟨hsum.congr_fun_ae ((ae_restrict_iff' measurableSet_square).2
    (hae.mono fun k h hk => (h hk).symm)), ?_⟩
  rw [setIntegral_congr_ae measurableSet_square hae, integral_add hDF hG,
    DG_integral_zero, add_zero, ← setIntegral_congr_ae measurableSet_square hdzDF]
  exact heq

end General

lemma cos_sin_form {m : ℕ} {q : ℝ → ℝ → ℂ} (hq : RangeM m q) (h0 : q 0 0 = 0) :
    ∃ d e : ℤ × ℤ → ℂ, q = fun x y => SP (box m) d x y + CP (box m) e x y := by
  obtain ⟨c, hc⟩ := hq
  refine ⟨fun r => I * c r.1 r.2, fun r => c r.1 r.2, funext fun x => funext fun y => ?_⟩
  have key : ∀ a b : ℤ, Complex.exp (I * ((a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ))) =
      (Real.cos ((a : ℝ) * x + (b : ℝ) * y) : ℂ) +
        (Real.sin ((a : ℝ) * x + (b : ℝ) * y) : ℂ) * I := by
    intro a b
    rw [show I * ((a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ)) =
        (((a : ℝ) * x + (b : ℝ) * y : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsum0 : ∑ a ∈ Finset.Icc (-(m : ℤ)) m, ∑ b ∈ Finset.Icc (-(m : ℤ)) m, c a b = 0 := by
    have := hc 0 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one] at this
    rw [← this, h0]
  have hdiff : (∑ a ∈ Finset.Icc (-(m : ℤ)) m, ∑ b ∈ Finset.Icc (-(m : ℤ)) m,
      c a b * Complex.exp (I * ((a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ)))) -
      (SP (box m) (fun r => I * c r.1 r.2) x y + CP (box m) (fun r => c r.1 r.2) x y) =
      ∑ a ∈ Finset.Icc (-(m : ℤ)) m, ∑ b ∈ Finset.Icc (-(m : ℤ)) m, c a b := by
    unfold SP CP box
    rw [Finset.sum_product, Finset.sum_product, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [key]; push_cast; ring
  rw [hc x y]
  linear_combination hdiff + hsum0

lemma dz_SPCP_zero (s : Finset (ℤ × ℤ)) (d e : ℤ × ℤ → ℂ) :
    dz (fun x y => SP s d x y + CP s e x y) 0 0 =
      ((∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ)) - I * ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ)) / 2 := by
  have hx : HasDerivAt (fun t => SP s d t 0 + CP s e t 0) (SPx s d 0 0 + CPx s e 0 0) 0 :=
    (hasDerivAt_SP_x s d 0 0).add (hasDerivAt_CP_x s e 0 0)
  have hy : HasDerivAt (fun t => SP s d 0 t + CP s e 0 t) (SPy s d 0 0 + CPy s e 0 0) 0 :=
    (hasDerivAt_SP_y s d 0 0).add (hasDerivAt_CP_y s e 0 0)
  simp only [dz]
  rw [hx.deriv, hy.deriv]
  simp [SPx, SPy, CPx, CPy]

lemma dzb_SPCP_zero (s : Finset (ℤ × ℤ)) (d e : ℤ × ℤ → ℂ) :
    dzb (fun x y => SP s d x y + CP s e x y) 0 0 =
      ((∑ r ∈ s, d r * ((r.1 : ℝ) : ℂ)) + I * ∑ r ∈ s, d r * ((r.2 : ℝ) : ℂ)) / 2 := by
  have hx : HasDerivAt (fun t => SP s d t 0 + CP s e t 0) (SPx s d 0 0 + CPx s e 0 0) 0 :=
    (hasDerivAt_SP_x s d 0 0).add (hasDerivAt_CP_x s e 0 0)
  have hy : HasDerivAt (fun t => SP s d 0 t + CP s e 0 t) (SPy s d 0 0 + CPy s e 0 0) 0 :=
    (hasDerivAt_SP_y s d 0 0).add (hasDerivAt_CP_y s e 0 0)
  simp only [dzb]
  rw [hx.deriv, hy.deriv]
  simp [SPx, SPy, CPx, CPy]

/-- The class without oddness: trigonometric polynomials of range `m` with `q(0) = 0`,
`∂_z q(0) = 1`, `∂_z̄ q(0) = 0`. -/
def Qm0 (m : ℕ) : Set (ℝ → ℝ → ℂ) :=
  {q | RangeM m q ∧ q 0 0 = 0 ∧ dz q 0 0 = 1 ∧ dzb q 0 0 = 0}

lemma Qm_subset (m : ℕ) : Qm m ⊆ Qm0 m := fun q ⟨h1, h2, h3, h4⟩ =>
  ⟨h1, by have := h2 0 0; rw [neg_zero] at this; linear_combination this / 2, h3, h4⟩

lemma Qm0_to_core {m : ℕ} {q : ℝ → ℝ → ℂ} (hq : q ∈ Qm0 m) :
    ∃ d e : ℤ × ℤ → ℂ, (q = fun x y => SP (box m) d x y + CP (box m) e x y) ∧
      ∑ r ∈ box m, d r * ((r.1 : ℝ) : ℂ) = 1 ∧ ∑ r ∈ box m, d r * ((r.2 : ℝ) : ℂ) = I := by
  obtain ⟨hR, h0, h1, h2⟩ := hq
  obtain ⟨d, e, hq'⟩ := cos_sin_form hR h0
  subst hq'
  rw [dz_SPCP_zero] at h1
  rw [dzb_SPCP_zero] at h2
  set α := ∑ r ∈ box m, d r * ((r.1 : ℝ) : ℂ)
  set β := ∑ r ∈ box m, d r * ((r.2 : ℝ) : ℂ)
  refine ⟨d, e, rfl, ?_, ?_⟩
  · linear_combination h1 + h2
  · linear_combination (-I) * h2 - (-I) * h1 + β * I_sq

/-! ## Main theorems -/

/-- Strong form of the inherited lemma (paper line 657, Lemma 1 of `disp_theory.md`), without
oddness: for every `m` and every trigonometric polynomial `q` of range `m` with `q(0) = 0`,
`∂_z q(0) = 1`, `∂_z̄ q(0) = 0`, `∂_z(q/p₀)` is Bochner integrable on the square and
`∫_𝕋 ∂_z(q/p₀) d²k = -2π`. -/
theorem integral_dz_eq_of_zero {m : ℕ} {q : ℝ → ℝ → ℂ} (hq : q ∈ Qm0 m) :
    IntegrableOn (fun k : ℝ × ℝ => dz (fun x y => q x y / (p0 x y : ℂ)) k.1 k.2) square ∧
      ∫ k in square, dz (fun x y => q x y / (p0 x y : ℂ)) k.1 k.2 = -(2 * π) := by
  obtain ⟨d, e, rfl, hα, hβ⟩ := Qm0_to_core hq
  exact core_integral_gen (box m) d e hα hβ

/-- Strong form of the lower bound: `1 ≤ J(q)` for every `q ∈ Qm0 m` (no oddness). -/
theorem one_le_J_of_zero {m : ℕ} {q : ℝ → ℝ → ℂ} (hq : q ∈ Qm0 m) : 1 ≤ J q :=
  cs_step _ (integral_dz_eq_of_zero hq).1 (integral_dz_eq_of_zero hq).2

/-- The inherited lemma in the paper's form (paper line 657): for every `m` and every
`q ∈ Q_m`, `∂_z(q/p₀)` is Bochner integrable on the square and `∫_𝕋 ∂_z(q/p₀) d²k = -2π`. -/
theorem integral_dz_eq {m : ℕ} {q : ℝ → ℝ → ℂ} (hq : q ∈ Qm m) :
    IntegrableOn (fun k : ℝ × ℝ => dz (fun x y => q x y / (p0 x y : ℂ)) k.1 k.2) square ∧
      ∫ k in square, dz (fun x y => q x y / (p0 x y : ℂ)) k.1 k.2 = -(2 * π) :=
  integral_dz_eq_of_zero (Qm_subset m hq)

/-- Theorem `thm:larged`(b), lower bound, pointwise in `q` (paper lines 206 and 657):
`1 ≤ J(q)` for every `m` and every `q ∈ Q_m`. -/
theorem one_le_J {m : ℕ} {q : ℝ → ℝ → ℂ} (hq : q ∈ Qm m) : 1 ≤ J q :=
  one_le_J_of_zero (Qm_subset m hq)

/-- Theorem `thm:larged`(b), lower bound (paper line 206): `J_m ≥ 1`, with `J_m` the infimum over
`Q_m` (attainment, paper line 655, is not needed). -/
theorem one_le_Jm (m : ℕ) : 1 ≤ Jm m := le_iInf₂ fun _ hq => one_le_J hq

/-- The same bound for the infimum over the larger class `Qm0 m` (no oddness). -/
theorem one_le_Jm0 (m : ℕ) : 1 ≤ ⨅ q ∈ Qm0 m, J q := le_iInf₂ fun _ hq => one_le_J_of_zero hq

/-! ## Explicit instances -/

/-- `q = sin x + i sin y`. -/
def q1 (x y : ℝ) : ℂ := (Real.sin x : ℂ) + I * (Real.sin y : ℂ)

theorem q1_mem : q1 ∈ Qm 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun a b => if a = 1 ∧ b = 0 then -I / 2 else if a = -1 ∧ b = 0 then I / 2
      else if a = 0 ∧ b = 1 then 1 / 2 else if a = 0 ∧ b = -1 then -1 / 2 else 0, fun x y => ?_⟩
    have key : ∀ a b : ℤ, Complex.exp (I * ((a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ))) =
        (Real.cos ((a : ℝ) * x + (b : ℝ) * y) : ℂ) +
          (Real.sin ((a : ℝ) * x + (b : ℝ) * y) : ℂ) * I := by
      intro a b
      rw [show I * ((a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ)) =
          (((a : ℝ) * x + (b : ℝ) * y : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hI : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    simp only [key, hI]
    simp [q1, Finset.sum_insert]
    linear_combination (Complex.sin (x : ℂ)) * I_sq
  · intro x y; simp only [q1, Real.sin_neg]; push_cast; ring
  · simp only [dz, q1]
    have h1 : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ) + I * (Real.sin 0 : ℂ)) 1 0 := by
      have := ((Real.hasDerivAt_sin 0).ofReal_comp).add_const (I * (Real.sin 0 : ℂ))
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => (Real.sin 0 : ℂ) + I * (Real.sin t : ℂ)) I 0 := by
      have := (((Real.hasDerivAt_sin 0).ofReal_comp).const_mul I).const_add (Real.sin 0 : ℂ)
      simpa using this
    rw [h1.deriv, h2.deriv]
    linear_combination (-1 / 2 : ℂ) * I_sq
  · simp only [dzb, q1]
    have h1 : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ) + I * (Real.sin 0 : ℂ)) 1 0 := by
      have := ((Real.hasDerivAt_sin 0).ofReal_comp).add_const (I * (Real.sin 0 : ℂ))
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => (Real.sin 0 : ℂ) + I * (Real.sin t : ℂ)) I 0 := by
      have := (((Real.hasDerivAt_sin 0).ofReal_comp).const_mul I).const_add (Real.sin 0 : ℂ)
      simpa using this
    rw [h1.deriv, h2.deriv]
    linear_combination (1 / 2 : ℂ) * I_sq

/-- The instance satisfies the conclusions: `∫ ∂_z(q₁/p₀) = -2π` and `J(q₁) ≥ 1`. -/
theorem q1_integral :
    ∫ k in square, dz (fun x y => q1 x y / (p0 x y : ℂ)) k.1 k.2 = -(2 * π) :=
  (integral_dz_eq q1_mem).2

theorem q1_J : 1 ≤ J q1 := one_le_J q1_mem

/-- A non odd instance of `Qm0 1`: `q₂ = sin x + i sin y + (1 - cos x)`. -/
def q2 (x y : ℝ) : ℂ := (Real.sin x : ℂ) + I * (Real.sin y : ℂ) + ((1 - Real.cos x : ℝ) : ℂ)

theorem q2_mem : q2 ∈ Qm0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun a b => if a = 1 ∧ b = 0 then -I / 2 - 1 / 2 else if a = -1 ∧ b = 0 then I / 2 - 1 / 2
      else if a = 0 ∧ b = 1 then 1 / 2 else if a = 0 ∧ b = -1 then -1 / 2
      else if a = 0 ∧ b = 0 then 1 else 0, fun x y => ?_⟩
    have key : ∀ a b : ℤ, Complex.exp (I * ((a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ))) =
        (Real.cos ((a : ℝ) * x + (b : ℝ) * y) : ℂ) +
          (Real.sin ((a : ℝ) * x + (b : ℝ) * y) : ℂ) * I := by
      intro a b
      rw [show I * ((a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ)) =
          (((a : ℝ) * x + (b : ℝ) * y : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hI : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    simp only [key, hI]
    simp [q2, Finset.sum_insert]
    linear_combination (Complex.sin (x : ℂ)) * I_sq
  · simp [q2]
  · simp only [dz, q2]
    have h1 : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ) + I * (Real.sin 0 : ℂ) +
        ((1 - Real.cos t : ℝ) : ℂ)) 1 0 := by
      have := (((Real.hasDerivAt_sin 0).ofReal_comp).add_const (I * (Real.sin 0 : ℂ))).fun_add
        (((Real.hasDerivAt_cos 0).const_sub 1).ofReal_comp)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => (Real.sin 0 : ℂ) + I * (Real.sin t : ℂ) +
        ((1 - Real.cos 0 : ℝ) : ℂ)) I 0 := by
      have := ((((Real.hasDerivAt_sin 0).ofReal_comp).const_mul I).const_add
        (Real.sin 0 : ℂ)).add_const ((1 - Real.cos 0 : ℝ) : ℂ)
      simpa using this
    rw [h1.deriv, h2.deriv]
    linear_combination (-1 / 2 : ℂ) * I_sq
  · simp only [dzb, q2]
    have h1 : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ) + I * (Real.sin 0 : ℂ) +
        ((1 - Real.cos t : ℝ) : ℂ)) 1 0 := by
      have := (((Real.hasDerivAt_sin 0).ofReal_comp).add_const (I * (Real.sin 0 : ℂ))).fun_add
        (((Real.hasDerivAt_cos 0).const_sub 1).ofReal_comp)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => (Real.sin 0 : ℂ) + I * (Real.sin t : ℂ) +
        ((1 - Real.cos 0 : ℝ) : ℂ)) I 0 := by
      have := ((((Real.hasDerivAt_sin 0).ofReal_comp).const_mul I).const_add
        (Real.sin 0 : ℂ)).add_const ((1 - Real.cos 0 : ℝ) : ℂ)
      simpa using this
    rw [h1.deriv, h2.deriv]
    linear_combination (1 / 2 : ℂ) * I_sq

/-- `q₂` is not odd, so `Qm0 1` is strictly larger than `Qm 1`. -/
theorem q2_not_odd : ¬ ∀ x y, q2 (-x) (-y) = -q2 x y := by
  intro h
  have := h π 0
  simp [q2] at this
  norm_num at this

theorem q2_integral :
    ∫ k in square, dz (fun x y => q2 x y / (p0 x y : ℂ)) k.1 k.2 = -(2 * π) :=
  (integral_dz_eq_of_zero q2_mem).2

theorem q2_J : 1 ≤ J q2 := one_le_J_of_zero q2_mem

/-- An instance of the hypotheses of `core_integral` and `core_J`: `s = {(1,0), (0,1)}`,
`d(1,0) = 1`, `d(0,1) = i`, which is `q = sin x + i sin y`. -/
theorem core_hyp_instance :
    ∑ r ∈ ({(1, 0), (0, 1)} : Finset (ℤ × ℤ)),
        (fun r : ℤ × ℤ => if r = (1, 0) then (1 : ℂ) else I) r * ((r.1 : ℝ) : ℂ) = 1 ∧
      ∑ r ∈ ({(1, 0), (0, 1)} : Finset (ℤ × ℤ)),
        (fun r : ℤ × ℤ => if r = (1, 0) then (1 : ℂ) else I) r * ((r.2 : ℝ) : ℂ) = I := by
  constructor <;> simp

end Qgeo.LargeRangeLower

#print axioms Qgeo.LargeRangeLower.core_integral
#print axioms Qgeo.LargeRangeLower.core_J
#print axioms Qgeo.LargeRangeLower.integral_dz_eq
#print axioms Qgeo.LargeRangeLower.one_le_J
#print axioms Qgeo.LargeRangeLower.one_le_Jm
#print axioms Qgeo.LargeRangeLower.q1_mem
#print axioms Qgeo.LargeRangeLower.q1_integral
#print axioms Qgeo.LargeRangeLower.q1_J
#print axioms Qgeo.LargeRangeLower.core_hyp_instance
#print axioms Qgeo.LargeRangeLower.cs_step
#print axioms Qgeo.LargeRangeLower.core_integral_gen
#print axioms Qgeo.LargeRangeLower.integral_dz_eq_of_zero
#print axioms Qgeo.LargeRangeLower.one_le_J_of_zero
#print axioms Qgeo.LargeRangeLower.one_le_Jm0
#print axioms Qgeo.LargeRangeLower.q2_mem
#print axioms Qgeo.LargeRangeLower.q2_not_odd
#print axioms Qgeo.LargeRangeLower.q2_integral
#print axioms Qgeo.LargeRangeLower.q2_J
