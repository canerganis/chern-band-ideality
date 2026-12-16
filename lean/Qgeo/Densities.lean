import Mathlib

/-!
# Pointwise densities behind the functional `T`

Machine check of the pointwise identities of `qgeo/paper/main.tex` (Section "Quantum geometry",
lines 113 to 117) and of paragraph "(S2) Densities" of `qgeo/paper/app_unconditional.tex`.
Nothing global: no integrals, no degree, no Chern number.

## Conventions

* Inner product. Mathlib's `⟪u, v⟫_ℂ` is conjugate linear in the FIRST argument and linear in
  the second. This is the physicists' bra-ket convention: `⟨u|v⟩ = ⟪u, v⟫_ℂ`, and
  `⟨u|Q|v⟩ = ⟪u, Q v⟫_ℂ`. So the paper's `F = -2 Im⟨∂ₓψ|Q|∂ᵧψ⟩` is literally
  `F = -2 * (⟪ψx, Q ψy⟫_ℂ).im` below.
* `Q = 1 - |ψ⟩⟨ψ|`, i.e. `Q v = v - ⟪ψ, v⟫_ℂ • ψ`.
* `∂_z = (∂ₓ - i ∂ᵧ)/2`, `∂_z̄ = (∂ₓ + i ∂ᵧ)/2`, `z = x + i y`.
-/

open Complex
open scoped InnerProductSpace

namespace Qgeo.Densities

/-! ## Part 1. Any number of bands (main.tex 115 to 117) -/

section PartOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `Q = 1 - |ψ⟩⟨ψ|`, the projector orthogonal to `ψ` when `‖ψ‖ = 1`. -/
noncomputable def Q (ψ v : E) : E := v - ⟪ψ, v⟫_ℂ • ψ

/-- `∂_z ψ = (∂ₓψ - i ∂ᵧψ)/2` built from the two tangent vectors. -/
noncomputable def dz (ψx ψy : E) : E := (1 / 2 : ℂ) • (ψx - I • ψy)

/-- `∂_z̄ ψ = (∂ₓψ + i ∂ᵧψ)/2`. -/
noncomputable def dzb (ψx ψy : E) : E := (1 / 2 : ℂ) • (ψx + I • ψy)

/-- `tr g = |Q ∂ₓψ|² + |Q ∂ᵧψ|²`. -/
noncomputable def trg (ψ ψx ψy : E) : ℝ := ‖Q ψ ψx‖ ^ 2 + ‖Q ψ ψy‖ ^ 2

/-- `F = -2 Im ⟨∂ₓψ|Q|∂ᵧψ⟩` (paper's sign). -/
noncomputable def F (ψ ψx ψy : E) : ℝ := -2 * (⟪ψx, Q ψ ψy⟫_ℂ).im

/-- `e_z = |Q ∂_z ψ|²`. -/
noncomputable def ez (ψ ψx ψy : E) : ℝ := ‖Q ψ (dz ψx ψy)‖ ^ 2

/-- `e_z̄ = |Q ∂_z̄ ψ|²`. -/
noncomputable def ezb (ψ ψx ψy : E) : ℝ := ‖Q ψ (dzb ψx ψy)‖ ^ 2

lemma inner_self_of_unit {ψ : E} (hψ : ‖ψ‖ = 1) : ⟪ψ, ψ⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hψ]; simp

lemma Q_add (ψ a b : E) : Q ψ (a + b) = Q ψ a + Q ψ b := by
  simp only [Q, inner_add_right, add_smul]; abel

lemma Q_sub (ψ a b : E) : Q ψ (a - b) = Q ψ a - Q ψ b := by
  simp only [Q, inner_sub_right, sub_smul]; abel

lemma Q_smul (ψ a : E) (c : ℂ) : Q ψ (c • a) = c • Q ψ a := by
  simp only [Q, inner_smul_right, smul_sub, mul_smul]

lemma Q_self {ψ : E} (hψ : ‖ψ‖ = 1) : Q ψ ψ = 0 := by
  simp [Q, hψ]

lemma inner_Q_left {ψ : E} (hψ : ‖ψ‖ = 1) (v : E) : ⟪ψ, Q ψ v⟫_ℂ = 0 := by
  simp [Q, hψ]

/-- `⟨u|Q|v⟩ = ⟨Qu|Qv⟩` (Q is a self adjoint idempotent). -/
lemma inner_Q_Q {ψ : E} (hψ : ‖ψ‖ = 1) (u v : E) :
    ⟪Q ψ u, Q ψ v⟫_ℂ = ⟪u, Q ψ v⟫_ℂ := by
  rw [show Q ψ u = u - ⟪ψ, u⟫_ℂ • ψ from rfl, inner_sub_left, inner_smul_left,
    inner_Q_left hψ, mul_zero, sub_zero]

lemma inner_I_smul_re (a b : E) : (⟪a, I • b⟫_ℂ).re = -(⟪a, b⟫_ℂ).im := by
  rw [inner_smul_right, Complex.I_mul_re]

lemma norm_half_sq (v : E) : ‖(1 / 2 : ℂ) • v‖ ^ 2 = ‖v‖ ^ 2 / 4 := by
  rw [norm_smul, mul_pow]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]; ring

lemma norm_I_smul (b : E) : ‖I • b‖ = ‖b‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

/-- `|(a - i b)/2|² = (|a|² + |b|² + 2 Im⟨a|b⟩)/4`. -/
lemma norm_half_sub_I_sq (a b : E) :
    ‖(1 / 2 : ℂ) • (a - I • b)‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (⟪a, b⟫_ℂ).im) / 4 := by
  rw [norm_half_sq, norm_sub_sq (𝕜 := ℂ), norm_I_smul, RCLike.re_to_complex, inner_I_smul_re]
  ring

/-- `|(a + i b)/2|² = (|a|² + |b|² - 2 Im⟨a|b⟩)/4`. -/
lemma norm_half_add_I_sq (a b : E) :
    ‖(1 / 2 : ℂ) • (a + I • b)‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (⟪a, b⟫_ℂ).im) / 4 := by
  rw [norm_half_sq, norm_add_sq (𝕜 := ℂ), norm_I_smul, RCLike.re_to_complex, inner_I_smul_re]
  ring

lemma ez_eq {ψ : E} (ψx ψy : E) :
    ez ψ ψx ψy = (‖Q ψ ψx‖ ^ 2 + ‖Q ψ ψy‖ ^ 2 + 2 * (⟪Q ψ ψx, Q ψ ψy⟫_ℂ).im) / 4 := by
  rw [ez, dz, Q_smul, Q_sub, Q_smul, norm_half_sub_I_sq]

lemma ezb_eq {ψ : E} (ψx ψy : E) :
    ezb ψ ψx ψy = (‖Q ψ ψx‖ ^ 2 + ‖Q ψ ψy‖ ^ 2 - 2 * (⟪Q ψ ψx, Q ψ ψy⟫_ℂ).im) / 4 := by
  rw [ezb, dzb, Q_smul, Q_add, Q_smul, norm_half_add_I_sq]

/-- main.tex 117: `tr g = 2 (e_z + e_z̄)`. Holds for arbitrary tangent vectors. -/
theorem trg_eq_two_mul {ψ : E} (ψx ψy : E) :
    trg ψ ψx ψy = 2 * (ez ψ ψx ψy + ezb ψ ψx ψy) := by
  rw [ez_eq, ezb_eq, trg]; ring

/-- main.tex 117: `F = 2 (e_z̄ - e_z)`, for a unit vector `ψ`. -/
theorem F_eq_two_mul {ψ : E} (hψ : ‖ψ‖ = 1) (ψx ψy : E) :
    F ψ ψx ψy = 2 * (ezb ψ ψx ψy - ez ψ ψx ψy) := by
  rw [ez_eq, ezb_eq, F, inner_Q_Q hψ]; ring

/-- `tr g - F = 4 e_z`. -/
theorem trg_sub_F {ψ : E} (hψ : ‖ψ‖ = 1) (ψx ψy : E) :
    trg ψ ψx ψy - F ψ ψx ψy = 4 * ez ψ ψx ψy := by
  rw [trg_eq_two_mul, F_eq_two_mul hψ]; ring

/-- `tr g + F = 4 e_z̄`. -/
theorem trg_add_F {ψ : E} (hψ : ‖ψ‖ = 1) (ψx ψy : E) :
    trg ψ ψx ψy + F ψ ψx ψy = 4 * ezb ψ ψx ψy := by
  rw [trg_eq_two_mul, F_eq_two_mul hψ]; ring

theorem ez_nonneg (ψ ψx ψy : E) : 0 ≤ ez ψ ψx ψy := by
  unfold ez; positivity

theorem ezb_nonneg (ψ ψx ψy : E) : 0 ≤ ezb ψ ψx ψy := by
  unfold ezb; positivity

/-- `tr g - F ≥ 0`. -/
theorem F_le_trg {ψ : E} (hψ : ‖ψ‖ = 1) (ψx ψy : E) : F ψ ψx ψy ≤ trg ψ ψx ψy := by
  have h1 := trg_sub_F hψ ψx ψy
  have h2 := ez_nonneg ψ ψx ψy
  linarith

/-- `tr g + F ≥ 0`. -/
theorem neg_F_le_trg {ψ : E} (hψ : ‖ψ‖ = 1) (ψx ψy : E) : -F ψ ψx ψy ≤ trg ψ ψx ψy := by
  have h1 := trg_add_F hψ ψx ψy
  have h2 := ezb_nonneg ψ ψx ψy
  linarith

/-- The trace inequality `|F| ≤ tr g`. -/
theorem abs_F_le_trg {ψ : E} (hψ : ‖ψ‖ = 1) (ψx ψy : E) : |F ψ ψx ψy| ≤ trg ψ ψx ψy :=
  abs_le.2 ⟨by linarith [neg_F_le_trg hψ ψx ψy], F_le_trg hψ ψx ψy⟩

end PartOne

/-! ## Part 2. Two bands, sphere form ((S2) Densities) -/

section PartTwo

/-- First component of the point of `S²` with stereographic coordinate `p`. -/
noncomputable def n1 (p : ℂ) : ℝ := 2 * p.re / (1 + normSq p)
/-- Second component. -/
noncomputable def n2 (p : ℂ) : ℝ := 2 * p.im / (1 + normSq p)
/-- Third component. -/
noncomputable def n3 (p : ℂ) : ℝ := (1 - normSq p) / (1 + normSq p)

lemma one_add_normSq_pos (p : ℂ) : 0 < 1 + normSq p := by
  linarith [normSq_nonneg p]

/-- `n(p)` lies on the unit sphere. -/
theorem n_mem_sphere (p : ℂ) : n1 p ^ 2 + n2 p ^ 2 + n3 p ^ 2 = 1 := by
  have hs := (one_add_normSq_pos p).ne'
  unfold n1 n2 n3
  field_simp
  rw [normSq_apply]
  ring

/-- `n(p) ≠ -ẑ`, so the stereographic coordinate is defined. -/
theorem one_add_n3_pos (p : ℂ) : 0 < 1 + n3 p := by
  have hs := one_add_normSq_pos p
  have hs' := hs.ne'
  have : 1 + n3 p = 2 / (1 + normSq p) := by
    unfold n3; field_simp; ring
  rw [this]; positivity

/-- The stereographic coordinate `(n₁ + i n₂)/(1 + n₃)` of `n(p)` is `p`. -/
theorem stereo_n (p : ℂ) : ((n1 p : ℂ) + (n2 p : ℂ) * I) / (1 + (n3 p : ℂ)) = p := by
  have hs := (one_add_normSq_pos p).ne'
  have h : (1 + (n3 p : ℂ)) = ((1 + n3 p : ℝ) : ℂ) := by push_cast; ring
  rw [h, div_eq_iff (by exact_mod_cast (one_add_n3_pos p).ne')]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    simp only [n1, n2, n3] <;> field_simp <;> ring

/-! Derivatives of `n ∘ f` along a real line, `f : ℝ → ℂ`. -/

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t := by
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t := by
  simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => normSq (f s)) (2 * ((f t).re * f'.re + (f t).im * f'.im)) t := by
  have h := ((hasDerivAt_re hf).fun_mul (hasDerivAt_re hf)).fun_add
    ((hasDerivAt_im hf).fun_mul (hasDerivAt_im hf))
  convert h using 1
  · funext s; exact normSq_apply _
  · ring

/-- Explicit value of `d/dt n₁(f t)` (used only as a rewriting target). -/
noncomputable def dn1 (p d : ℂ) : ℝ :=
  (2 * d.re * (1 + normSq p) - 2 * p.re * (2 * (p.re * d.re + p.im * d.im))) / (1 + normSq p) ^ 2
noncomputable def dn2 (p d : ℂ) : ℝ :=
  (2 * d.im * (1 + normSq p) - 2 * p.im * (2 * (p.re * d.re + p.im * d.im))) / (1 + normSq p) ^ 2
noncomputable def dn3 (p d : ℂ) : ℝ :=
  (-(2 * (p.re * d.re + p.im * d.im)) * (1 + normSq p)
    - (1 - normSq p) * (2 * (p.re * d.re + p.im * d.im))) / (1 + normSq p) ^ 2

lemma hasDerivAt_n1 {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => n1 (f s)) (dn1 (f t) f') t :=
  ((hasDerivAt_re hf).const_mul 2).fun_div ((hasDerivAt_normSq hf).const_add 1)
    (one_add_normSq_pos _).ne'

lemma hasDerivAt_n2 {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => n2 (f s)) (dn2 (f t) f') t :=
  ((hasDerivAt_im hf).const_mul 2).fun_div ((hasDerivAt_normSq hf).const_add 1)
    (one_add_normSq_pos _).ne'

lemma hasDerivAt_n3 {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => n3 (f s)) (dn3 (f t) f') t :=
  ((hasDerivAt_normSq hf).const_sub 1).fun_div ((hasDerivAt_normSq hf).const_add 1)
    (one_add_normSq_pos _).ne'

/-- Conformality of the inverse stereographic map: `|dn(d)|² = 4|d|²/(1+|p|²)²`. -/
lemma dn_sq_sum (p d : ℂ) :
    dn1 p d ^ 2 + dn2 p d ^ 2 + dn3 p d ^ 2 = 4 * normSq d / (1 + normSq p) ^ 2 := by
  have hs := (one_add_normSq_pos p).ne'
  unfold dn1 dn2 dn3
  field_simp
  simp only [normSq_apply]
  ring

/-- The triple product `n · (dn(d) × dn(e))` in coordinates. -/
lemma triple_alg (p d e : ℂ) :
    n1 p * (dn2 p d * dn3 p e - dn3 p d * dn2 p e)
      + n2 p * (dn3 p d * dn1 p e - dn1 p d * dn3 p e)
      + n3 p * (dn1 p d * dn2 p e - dn2 p d * dn1 p e)
      = 4 * (d.re * e.im - d.im * e.re) / (1 + normSq p) ^ 2 := by
  have hs := (one_add_normSq_pos p).ne'
  unfold n1 n2 n3 dn1 dn2 dn3
  field_simp
  simp only [normSq_apply]
  ring

variable (w : ℝ → ℝ → ℂ) (x y : ℝ)

/-- `∂ₓ w` at `(x, y)` (Mathlib derivative along `x`). -/
noncomputable def wx : ℂ := deriv (fun t => w t y) x
/-- `∂ᵧ w` at `(x, y)`. -/
noncomputable def wy : ℂ := deriv (fun s => w x s) y
/-- `∂_z w = (∂ₓ w - i ∂ᵧ w)/2`. -/
noncomputable def dzw : ℂ := (wx w x y - I * wy w x y) / 2
/-- `∂_z̄ w = (∂ₓ w + i ∂ᵧ w)/2`. -/
noncomputable def dzbw : ℂ := (wx w x y + I * wy w x y) / 2

/-- `∂ₓ (nᵢ ∘ w)` at `(x, y)`: the actual derivative of the composed map. -/
noncomputable def nx (n : ℂ → ℝ) : ℝ := deriv (fun t => n (w t y)) x
/-- `∂ᵧ (nᵢ ∘ w)` at `(x, y)`. -/
noncomputable def ny (n : ℂ → ℝ) : ℝ := deriv (fun s => n (w x s)) y

/-- `|∇n|² = |∂ₓ n|² + |∂ᵧ n|²` (Euclidean norm in `ℝ³`). -/
noncomputable def gradSq : ℝ :=
  (nx w x y n1 ^ 2 + nx w x y n2 ^ 2 + nx w x y n3 ^ 2)
    + (ny w x y n1 ^ 2 + ny w x y n2 ^ 2 + ny w x y n3 ^ 2)

/-- `n · (∂ₓ n × ∂ᵧ n)` at `(x, y)`. -/
noncomputable def triple : ℝ :=
  n1 (w x y) * (nx w x y n2 * ny w x y n3 - nx w x y n3 * ny w x y n2)
    + n2 (w x y) * (nx w x y n3 * ny w x y n1 - nx w x y n1 * ny w x y n3)
    + n3 (w x y) * (nx w x y n1 * ny w x y n2 - nx w x y n2 * ny w x y n1)

/-- `𝒥 = 4(|∂_z̄ w|² - |∂_z w|²)/(1 + |w|²)²`. -/
noncomputable def Jd : ℝ :=
  4 * (normSq (dzbw w x y) - normSq (dzw w x y)) / (1 + normSq (w x y)) ^ 2

/-- `e = (2/π) |∂_z w|²/(1 + |w|²)²`. -/
noncomputable def ed : ℝ :=
  (2 / Real.pi) * normSq (dzw w x y) / (1 + normSq (w x y)) ^ 2

variable {w x y}

lemma nx_eq (hx : DifferentiableAt ℝ (fun t => w t y) x) :
    nx w x y n1 = dn1 (w x y) (wx w x y) ∧ nx w x y n2 = dn2 (w x y) (wx w x y) ∧
      nx w x y n3 = dn3 (w x y) (wx w x y) :=
  ⟨(hasDerivAt_n1 hx.hasDerivAt).deriv, (hasDerivAt_n2 hx.hasDerivAt).deriv,
    (hasDerivAt_n3 hx.hasDerivAt).deriv⟩

lemma ny_eq (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    ny w x y n1 = dn1 (w x y) (wy w x y) ∧ ny w x y n2 = dn2 (w x y) (wy w x y) ∧
      ny w x y n3 = dn3 (w x y) (wy w x y) :=
  ⟨(hasDerivAt_n1 hy.hasDerivAt).deriv, (hasDerivAt_n2 hy.hasDerivAt).deriv,
    (hasDerivAt_n3 hy.hasDerivAt).deriv⟩

lemma normSq_half_sub_I (p q : ℂ) :
    normSq ((p - I * q) / 2) = ((p.re + q.im) ^ 2 + (p.im - q.re) ^ 2) / 4 := by
  rw [normSq_div, normSq_ofNat, normSq_apply]
  simp
  ring

lemma normSq_half_add_I (p q : ℂ) :
    normSq ((p + I * q) / 2) = ((p.re - q.im) ^ 2 + (p.im + q.re) ^ 2) / 4 := by
  rw [normSq_div, normSq_ofNat, normSq_apply]
  simp
  ring

/-- `|∇n|² = 4(|∂ₓw|² + |∂ᵧw|²)/(1 + |w|²)²`. -/
theorem gradSq_eq (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    gradSq w x y = 4 * (normSq (wx w x y) + normSq (wy w x y)) / (1 + normSq (w x y)) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := nx_eq hx
  obtain ⟨k1, k2, k3⟩ := ny_eq hy
  rw [gradSq, h1, h2, h3, k1, k2, k3, dn_sq_sum, dn_sq_sum]
  ring

/-- (S2): `½ |∇n|² = 𝒥 + 4π e`. -/
theorem half_gradSq_eq (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    gradSq w x y / 2 = Jd w x y + 4 * Real.pi * ed w x y := by
  have hs := (one_add_normSq_pos (w x y)).ne'
  have hpi := Real.pi_pos.ne'
  rw [gradSq_eq hx hy, Jd, ed, dzw, dzbw, normSq_half_sub_I, normSq_half_add_I,
    normSq_apply (wx w x y), normSq_apply (wy w x y)]
  field_simp
  ring

/-- (S2): `e ≥ 0`. -/
theorem ed_nonneg : 0 ≤ ed w x y := by
  unfold ed
  exact div_nonneg (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (normSq_nonneg _))
    (sq_nonneg _)

/-- (S2), orientation: `𝒥 = - n · (∂ₓ n × ∂ᵧ n)`. With the outward orientation of `S²`,
`𝒥` is minus the pulled back area density, so antiholomorphic `w` counts positively. -/
theorem Jd_eq_neg_triple (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    Jd w x y = - triple w x y := by
  obtain ⟨h1, h2, h3⟩ := nx_eq hx
  obtain ⟨k1, k2, k3⟩ := ny_eq hy
  have hs := (one_add_normSq_pos (w x y)).ne'
  rw [triple, h1, h2, h3, k1, k2, k3, triple_alg, Jd, dzw, dzbw, normSq_half_sub_I,
    normSq_half_add_I]
  field_simp
  ring

end PartTwo

/-! ## Part 3. The link for `N = 2`

Section `ψ(p) = (e₀ + p e₁)/√(1 + |p|²)` for an orthonormal pair `e₀, e₁`; in `ℂ²` with the
standard basis this is `ψ = (1, w)/√(1 + |w|²)`. Its Bloch vector `⟨ψ|σ|ψ⟩` is `n(w)` above,
i.e. `ψ` is the `+1` eigenvector of `n · σ`. -/

section PartThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pythagoras for `Q`: `|Q v|² = |v|² - |⟨ψ|v⟩|²` when `‖ψ‖ = 1`. -/
lemma norm_Q_sq {ψ : E} (hψ : ‖ψ‖ = 1) (v : E) :
    ‖Q ψ v‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪ψ, v⟫_ℂ‖ ^ 2 := by
  rw [Q, norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hψ, mul_one,
    ← inner_conj_symm v ψ, Complex.mul_conj, RCLike.re_to_complex, ofReal_re,
    ← Complex.sq_norm]
  ring

variable (e0 e1 : E)

/-- `(1, p)` as `e₀ + p e₁`. -/
noncomputable def vec (p : ℂ) : E := e0 + p • e1

/-- `1/√(1 + |p|²)`. -/
noncomputable def cS (p : ℂ) : ℝ := (Real.sqrt (1 + normSq p))⁻¹

/-- The section `ψ(p) = (e₀ + p e₁)/√(1 + |p|²)`. -/
noncomputable def sec (p : ℂ) : E := ((cS p : ℝ) : ℂ) • vec e0 e1 p

variable {e0 e1}

lemma cS_mul_self (p : ℂ) : cS p * cS p = 1 / (1 + normSq p) := by
  rw [cS, ← mul_inv, Real.mul_self_sqrt (one_add_normSq_pos p).le, one_div]

lemma norm_vec_sq (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) (p : ℂ) :
    ‖vec e0 e1 p‖ ^ 2 = 1 + normSq p := by
  rw [vec, norm_add_sq (𝕜 := ℂ), inner_smul_right, h01, mul_zero, norm_smul, h0, h1, mul_one,
    Complex.sq_norm]
  simp

lemma norm_sec (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) (p : ℂ) :
    ‖sec e0 e1 p‖ = 1 := by
  have hs := one_add_normSq_pos p
  have hr := Real.sqrt_pos.2 hs
  have hv : ‖vec e0 e1 p‖ = Real.sqrt (1 + normSq p) := by
    rw [← norm_vec_sq h0 h1 h01 p, Real.sqrt_sq (norm_nonneg _)]
  rw [sec, norm_smul, hv, Complex.norm_real, Real.norm_eq_abs, cS, abs_of_pos (inv_pos.2 hr),
    inv_mul_cancel₀ hr.ne']

lemma Q_sec_vec (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) (p : ℂ) :
    Q (sec e0 e1 p) (vec e0 e1 p) = 0 := by
  have hr := Real.sqrt_pos.2 (one_add_normSq_pos p)
  have : vec e0 e1 p = ((Real.sqrt (1 + normSq p) : ℝ) : ℂ) • sec e0 e1 p := by
    rw [sec, smul_smul, ← ofReal_mul, cS, mul_inv_cancel₀ hr.ne', ofReal_one, one_smul]
  rw [this, Q_smul, Q_self (norm_sec h0 h1 h01 p), smul_zero]

lemma inner_sec_e1 (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) (p : ℂ) :
    ⟪sec e0 e1 p, e1⟫_ℂ = (cS p : ℂ) * (starRingEnd ℂ) p := by
  rw [sec, vec, inner_smul_left, inner_add_left, inner_smul_left, h01, inner_self_of_unit h1,
    Complex.conj_ofReal]
  ring

lemma norm_Q_e1_sq (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) (p : ℂ) :
    ‖Q (sec e0 e1 p) e1‖ ^ 2 = 1 / (1 + normSq p) := by
  have hs := (one_add_normSq_pos p).ne'
  rw [norm_Q_sq (norm_sec h0 h1 h01 p), h1, inner_sec_e1 h1 h01, Complex.sq_norm, map_mul,
    Complex.normSq_ofReal, Complex.normSq_conj, cS_mul_self]
  field_simp
  ring

/-- The derivative of `ψ ∘ f` is `cS • (f' • e₁)` plus a multiple of `(e₀ + f e₁)`. -/
lemma deriv_sec {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    ∃ c' : ℂ, deriv (fun s => sec e0 e1 (f s)) t
      = ((cS (f t) : ℝ) : ℂ) • (f' • e1) + c' • vec e0 e1 (f t) := by
  have hc : HasDerivAt (fun s => ((cS (f s) : ℝ) : ℂ)) _ t :=
    HasDerivAt.ofReal_comp ((((hasDerivAt_normSq hf).const_add 1).sqrt
      (one_add_normSq_pos _).ne').fun_inv (Real.sqrt_pos.2 (one_add_normSq_pos _)).ne')
  have hv : HasDerivAt (fun s => vec e0 e1 (f s)) (f' • e1) t :=
    (hf.smul_const e1).const_add e0
  exact ⟨_, (hc.fun_smul hv).deriv⟩

/-- `Q ψ (∂ψ)` only sees the `e₁` part: the normalisation drops out. -/
lemma Q_half_comb {ψ v A B : E} (hv : Q ψ v = 0) (a b : ℂ) (k : ℂ) :
    Q ψ ((1 / 2 : ℂ) • ((A + a • v) + k • (B + b • v))) = Q ψ ((1 / 2 : ℂ) • (A + k • B)) := by
  simp only [Q_smul, Q_add, hv, smul_zero, add_zero]

variable (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0)
variable {w : ℝ → ℝ → ℂ} {x y : ℝ}
include h0 h1 h01

/-- Common computation for `e_z` and `e_z̄`. -/
lemma norm_Q_comb_sq (k : ℂ) (p dx dy : ℂ) :
    ‖Q (sec e0 e1 p) ((1 / 2 : ℂ) • (((cS p : ℝ) : ℂ) • (dx • e1)
        + k • (((cS p : ℝ) : ℂ) • (dy • e1))))‖ ^ 2
      = normSq ((dx + k * dy) / 2) / (1 + normSq p) ^ 2 := by
  have hs := one_add_normSq_pos p
  have hrw : (1 / 2 : ℂ) • (((cS p : ℝ) : ℂ) • (dx • e1) + k • (((cS p : ℝ) : ℂ) • (dy • e1)))
      = (((cS p : ℝ) : ℂ) * ((dx + k * dy) / 2)) • e1 := by
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  rw [hrw, Q_smul, norm_smul, mul_pow, norm_Q_e1_sq h0 h1 h01, Complex.sq_norm, map_mul,
    Complex.normSq_ofReal, cS_mul_self]
  have hs' := hs.ne'
  field_simp

/-- Part 3: `e_z = |Q ∂_z ψ|² = |∂_z w|²/(1 + |w|²)²` for `ψ = sec ∘ w`. -/
theorem ez_sec (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    ez (sec e0 e1 (w x y)) (deriv (fun t => sec e0 e1 (w t y)) x)
        (deriv (fun s => sec e0 e1 (w x s)) y)
      = normSq (dzw w x y) / (1 + normSq (w x y)) ^ 2 := by
  obtain ⟨a, ha⟩ := deriv_sec (e0 := e0) (e1 := e1) hx.hasDerivAt
  obtain ⟨b, hb⟩ := deriv_sec (e0 := e0) (e1 := e1) hy.hasDerivAt
  rw [ez, dz, ha, hb, sub_eq_add_neg, ← neg_smul,
    Q_half_comb (Q_sec_vec h0 h1 h01 (w x y)), norm_Q_comb_sq h0 h1 h01]
  congr 2
  rw [dzw, wx, wy]
  ring

/-- Part 3: `e_z̄ = |Q ∂_z̄ ψ|² = |∂_z̄ w|²/(1 + |w|²)²`. -/
theorem ezb_sec (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    ezb (sec e0 e1 (w x y)) (deriv (fun t => sec e0 e1 (w t y)) x)
        (deriv (fun s => sec e0 e1 (w x s)) y)
      = normSq (dzbw w x y) / (1 + normSq (w x y)) ^ 2 := by
  obtain ⟨a, ha⟩ := deriv_sec (e0 := e0) (e1 := e1) hx.hasDerivAt
  obtain ⟨b, hb⟩ := deriv_sec (e0 := e0) (e1 := e1) hy.hasDerivAt
  rw [ezb, dzb, ha, hb, Q_half_comb (Q_sec_vec h0 h1 h01 (w x y)), norm_Q_comb_sq h0 h1 h01]
  congr 2

/-- Part 3: `e = (2/π) e_z`. -/
theorem ed_eq_ez (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    ed w x y = (2 / Real.pi) * ez (sec e0 e1 (w x y)) (deriv (fun t => sec e0 e1 (w t y)) x)
        (deriv (fun s => sec e0 e1 (w x s)) y) := by
  rw [ez_sec h0 h1 h01 hx hy, ed]; ring

/-- Part 3: `tr g = |∇n|²/4`. -/
theorem trg_sec (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    trg (sec e0 e1 (w x y)) (deriv (fun t => sec e0 e1 (w t y)) x)
        (deriv (fun s => sec e0 e1 (w x s)) y) = gradSq w x y / 4 := by
  have hs := (one_add_normSq_pos (w x y)).ne'
  rw [trg_eq_two_mul, ez_sec h0 h1 h01 hx hy, ezb_sec h0 h1 h01 hx hy, gradSq_eq hx hy, dzw,
    dzbw, normSq_half_sub_I, normSq_half_add_I, normSq_apply (wx w x y),
    normSq_apply (wy w x y)]
  field_simp
  ring

/-- Part 3, sign check: for this section `F = 𝒥/2`. -/
theorem F_sec (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    F (sec e0 e1 (w x y)) (deriv (fun t => sec e0 e1 (w t y)) x)
        (deriv (fun s => sec e0 e1 (w x s)) y) = Jd w x y / 2 := by
  rw [F_eq_two_mul (norm_sec h0 h1 h01 _), ez_sec h0 h1 h01 hx hy, ezb_sec h0 h1 h01 hx hy, Jd]
  ring

end PartThree

/-! Concrete instance in `ℂ²`: `ψ = (1, w)/√(1 + |w|²)`. -/

section Concrete

/-- `ψ(p) = (1, p)/√(1 + |p|²)` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def psi2 (p : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  sec (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) p

lemma single_norm (i : Fin 2) : ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 i

lemma single_inner01 :
    ⟪(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
      EuclideanSpace.single 1 (1 : ℂ)⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (show (0 : Fin 2) ≠ 1 by decide)

variable {w : ℝ → ℝ → ℂ} {x y : ℝ}

/-- `|Q ∂_z ψ|² = |∂_z w|²/(1 + |w|²)²` for `ψ = (1, w)/√(1 + |w|²)`. -/
theorem ez_psi2 (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    ez (psi2 (w x y)) (deriv (fun t => psi2 (w t y)) x) (deriv (fun s => psi2 (w x s)) y)
      = normSq (dzw w x y) / (1 + normSq (w x y)) ^ 2 :=
  ez_sec (single_norm 0) (single_norm 1) single_inner01 hx hy

/-- `|Q ∂_z̄ ψ|² = |∂_z̄ w|²/(1 + |w|²)²` for `ψ = (1, w)/√(1 + |w|²)`. -/
theorem ezb_psi2 (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    ezb (psi2 (w x y)) (deriv (fun t => psi2 (w t y)) x) (deriv (fun s => psi2 (w x s)) y)
      = normSq (dzbw w x y) / (1 + normSq (w x y)) ^ 2 :=
  ezb_sec (single_norm 0) (single_norm 1) single_inner01 hx hy

/-- `tr g = |∇n|²/4` for `ψ = (1, w)/√(1 + |w|²)`. -/
theorem trg_psi2 (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    trg (psi2 (w x y)) (deriv (fun t => psi2 (w t y)) x) (deriv (fun s => psi2 (w x s)) y)
      = gradSq w x y / 4 :=
  trg_sec (single_norm 0) (single_norm 1) single_inner01 hx hy

/-- `e = (2/π) e_z` for `ψ = (1, w)/√(1 + |w|²)`. -/
theorem ed_psi2 (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    ed w x y = (2 / Real.pi)
      * ez (psi2 (w x y)) (deriv (fun t => psi2 (w t y)) x) (deriv (fun s => psi2 (w x s)) y) :=
  ed_eq_ez (single_norm 0) (single_norm 1) single_inner01 hx hy

/-- `F = 𝒥/2` for `ψ = (1, w)/√(1 + |w|²)`. -/
theorem F_psi2 (hx : DifferentiableAt ℝ (fun t => w t y) x)
    (hy : DifferentiableAt ℝ (fun s => w x s) y) :
    F (psi2 (w x y)) (deriv (fun t => psi2 (w t y)) x) (deriv (fun s => psi2 (w x s)) y)
      = Jd w x y / 2 :=
  F_sec (single_norm 0) (single_norm 1) single_inner01 hx hy

end Concrete


end Qgeo.Densities

#print axioms Qgeo.Densities.trg_eq_two_mul
#print axioms Qgeo.Densities.F_eq_two_mul
#print axioms Qgeo.Densities.abs_F_le_trg
#print axioms Qgeo.Densities.trg_sub_F
#print axioms Qgeo.Densities.trg_add_F
#print axioms Qgeo.Densities.n_mem_sphere
#print axioms Qgeo.Densities.stereo_n
#print axioms Qgeo.Densities.half_gradSq_eq
#print axioms Qgeo.Densities.ed_nonneg
#print axioms Qgeo.Densities.Jd_eq_neg_triple
#print axioms Qgeo.Densities.ez_psi2
#print axioms Qgeo.Densities.ezb_psi2
#print axioms Qgeo.Densities.trg_psi2
#print axioms Qgeo.Densities.ed_psi2
#print axioms Qgeo.Densities.F_psi2
