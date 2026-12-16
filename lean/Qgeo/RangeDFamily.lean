import Qgeo.BoxSharp
import Qgeo.ChebFactor
import Qgeo.FamilyGap

/-!
# The range `d` family of Theorem `thm:rangeD`: range, minimum, maximum, gap ratio

Paper: `qgeo/paper/main.tex`, Theorem `thm:rangeD` (line 176) and its proof in Appendix
`app:rangeD` (lines 638 to 649); the range one family of Theorem `thm:family` (lines 153 to 170,
proof lines 613 to 616).

The family is `H = (s_d(c) + ε) g_ρ` with `g_ρ = Qgeo.FamilyGap.h ρ`, `c = torusCore`
(`= 2cos²(k_x/2)cos²(k_y/2) - 1`, `p = 1 - c`), `s_d = chebFactor d` and
`ε = ρ²/(2 sin²(π/d))`.

* `H_range`: every component of `H` has Fourier support in the box `[-d, d]²`, in the form of
  `Qgeo.Bernstein` (main.tex 643: "since `w` has range one, `h` has range `d`").
* `norm_H_origin`, `min_H`: `|H(0)| = (1 + ε)ρ²/2`, and for every `d ≥ 1` there is `ρ₀ > 0` with
  `min |H| = (1 + ε)ρ²/2` exactly for `0 < ρ ≤ ρ₀`, attained at `k = 0` and only at the lattice
  points `p = 0` (main.tex 647, item 3). `min_H_two`: for `d = 2` the explicit `ρ₀ = 1/4`.
* `max_H`: `|max |H| - 2/d²| ≤ C ρ` for `0 < ρ ≤ 1` (main.tex 646, item 2), and
  `max_H_tendsto`: `max |H| → 2/d²`.
* `ratio_tendsto`: `r(ρ) / (ρ² d²/4) → 1` as `ρ → 0⁺` (main.tex 648, item 4, first half).

The new ingredient (not stated in the paper, which argues with `|z|`): a global *linear* lower
bound `|g_ρ| ≥ ν + (3/16) p` for `ρ² ≤ 1` (`norm_g_ge_lin`), from the sharpened certificate
`|q|² - p ≥ (3/16) p - (7/8) p²` (`normsq_q_sub_p_ge`). The bound `|q|² - p ≥ -p²/2` of Step 1
alone does not suffice in the core.

For `d = 1` Lean's convention `x / 0 = 0` makes `ε = 0` (`eps_one`) and `s_1 = 1`, so the family
is `g_ρ` itself, as the paper says ("for `d = 1` the multiplier is `1`").

What stays on paper: item 1 (`T/ρ² → 31/192`, needs the Chern number and Proposition `prop:J`),
the second half of item 4 (`T/r → 31/(48d²)`), the optimality remark.

The torus is `ℝ × ℝ` with `2π`-periodic functions; extrema are over the range on `ℝ × ℝ`.
-/

namespace Qgeo.RangeDFamily

open Polynomial Qgeo.BoxSharp Qgeo.ChebFactor Set Filter Topology

/-- `ε = ρ²/(2 sin²(π/d))` (main.tex 643). For `d = 1` it is `0` (see `eps_one`). -/
noncomputable def eps (d : ℕ) (ρ : ℝ) : ℝ := ρ ^ 2 / (2 * Real.sin (Real.pi / d) ^ 2)

/-- The multiplier `s_d(c) + ε`. -/
noncomputable def mult (d : ℕ) (ρ x y : ℝ) : ℝ := (chebFactor d).eval (torusCore x y) + eps d ρ

/-- The range `d` family `h = (s_d(c) + ε) g_ρ` (main.tex 643). -/
noncomputable def H (d : ℕ) (ρ x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mult d ρ x y • FamilyGap.h ρ x y

/-- `|H|` on the unrolled torus. -/
noncomputable def Hnorm (d : ℕ) (ρ : ℝ) (z : ℝ × ℝ) : ℝ := ‖H d ρ z.1 z.2‖

noncomputable def Hmin (d : ℕ) (ρ : ℝ) : ℝ := sInf (range (Hnorm d ρ))
noncomputable def Hmax (d : ℕ) (ρ : ℝ) : ℝ := sSup (range (Hnorm d ρ))
/-- The gap ratio `r = min |h| / max |h|`. -/
noncomputable def rD (d : ℕ) (ρ : ℝ) : ℝ := Hmin d ρ / Hmax d ρ

/-! ## Item 1: the range -/

/-- Real valued box polynomials of bidegree `(k, l)`. -/
abbrev RT (k l : ℕ) (F : ℝ → ℝ → ℝ) : Prop := TP k l (fun x y => ((F x y : ℝ) : ℂ))

theorem RT.congr {k l : ℕ} {F G : ℝ → ℝ → ℝ} (hF : RT k l F) (e : ∀ x y, F x y = G x y) :
    RT k l G :=
  TP.congr hF (fun x y => by
    show ((F x y : ℝ) : ℂ) = ((G x y : ℝ) : ℂ)
    rw [e x y])

theorem RT.mono {k l k' l' : ℕ} {F : ℝ → ℝ → ℝ} (hF : RT k l F) (hk : k ≤ k') (hl : l ≤ l') :
    RT k' l' F :=
  TP.mono hF hk hl

theorem RT.add {k l : ℕ} {F G : ℝ → ℝ → ℝ} (hF : RT k l F) (hG : RT k l G) :
    RT k l (fun x y => F x y + G x y) :=
  (TP.add hF hG).congr (fun x y => (Complex.ofReal_add (F x y) (G x y)).symm)

theorem RT.mul {k l k' l' : ℕ} {F G : ℝ → ℝ → ℝ} (hF : RT k l F) (hG : RT k' l' G) :
    RT (k + k') (l + l') (fun x y => F x y * G x y) :=
  (TP.mul hF hG).congr (fun x y => (Complex.ofReal_mul (F x y) (G x y)).symm)

theorem RT.const (k l : ℕ) (a : ℝ) : RT k l (fun _ _ => a) :=
  (TP.const k l (a : ℂ)).congr (fun _ _ => rfl)

theorem RT.cos_fst : RT 1 0 (fun x _ => Real.cos x) :=
  TP.cos_fst.congr (fun x _ => (Complex.ofReal_cos x).symm)

theorem RT.cos_snd : RT 0 1 (fun _ y => Real.cos y) :=
  TP.cos_snd.congr (fun _ y => (Complex.ofReal_cos y).symm)

theorem RT.sin_fst : RT 1 0 (fun x _ => Real.sin x) := by
  have h := TP.add (TP.smul (-Complex.I / 2) (TP.mode 1 0 1 0 (by omega) (by omega)))
    (TP.smul (Complex.I / 2) (TP.mode (-1) 0 1 0 (by omega) (by omega)))
  refine h.congr (fun x y => ?_)
  have h1 : E 1 0 x y = Complex.cos (x : ℂ) + Complex.sin (x : ℂ) * Complex.I := by
    rw [← Complex.exp_mul_I]
    unfold E
    congr 1
    push_cast
    ring
  have h2 : E (-1) 0 x y = Complex.cos (x : ℂ) - Complex.sin (x : ℂ) * Complex.I := by
    have e := Complex.exp_mul_I (-(x : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg] at e
    unfold E
    rw [show Complex.I * (((-1 : ℤ) : ℂ) * (x : ℂ) + ((0 : ℤ) : ℂ) * (y : ℂ))
      = -(x : ℂ) * Complex.I by push_cast; ring, e]
    ring
  show (-Complex.I / 2) * E 1 0 x y + (Complex.I / 2) * E (-1) 0 x y = ((Real.sin x : ℝ) : ℂ)
  rw [h1, h2, Complex.ofReal_sin]
  linear_combination (-(Complex.sin (x : ℂ))) * Complex.I_sq

theorem RT.sin_snd : RT 0 1 (fun _ y => Real.sin y) := by
  have h := TP.add (TP.smul (-Complex.I / 2) (TP.mode 0 1 0 1 (by omega) (by omega)))
    (TP.smul (Complex.I / 2) (TP.mode 0 (-1) 0 1 (by omega) (by omega)))
  refine h.congr (fun x y => ?_)
  have h1 : E 0 1 x y = Complex.cos (y : ℂ) + Complex.sin (y : ℂ) * Complex.I := by
    rw [← Complex.exp_mul_I]
    unfold E
    congr 1
    push_cast
    ring
  have h2 : E 0 (-1) x y = Complex.cos (y : ℂ) - Complex.sin (y : ℂ) * Complex.I := by
    have e := Complex.exp_mul_I (-(y : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg] at e
    unfold E
    rw [show Complex.I * (((0 : ℤ) : ℂ) * (x : ℂ) + ((-1 : ℤ) : ℂ) * (y : ℂ))
      = -(y : ℂ) * Complex.I by push_cast; ring, e]
    ring
  show (-Complex.I / 2) * E 0 1 x y + (Complex.I / 2) * E 0 (-1) x y = ((Real.sin y : ℝ) : ℂ)
  rw [h1, h2, Complex.ofReal_sin]
  linear_combination (-(Complex.sin (y : ℂ))) * Complex.I_sq

theorem RT.core : RT 1 1 torusCore :=
  TP.core.congr (fun _ _ => rfl)

theorem RT.poly (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k) {g : ℝ → ℝ → ℝ} (hg : RT 1 1 g) :
    RT k k (fun x y => P.eval (g x y)) :=
  TP.poly_eval k P hP hg

theorem RT.mult (d : ℕ) (hd : 1 ≤ d) (ρ : ℝ) : RT (d - 1) (d - 1) (mult d ρ) :=
  (RT.add (RT.poly (d - 1) (chebFactor d) (chebFactor_natDegree d (by omega)).le RT.core)
    (RT.const _ _ (eps d ρ))).congr (fun _ _ => rfl)

theorem RT.g0 (ρ : ℝ) :
    RT 1 1 (fun x y => ρ * (Real.sin x * (1 - FamilyGap.b + FamilyGap.b * Real.cos y))) := by
  have h := RT.mul (RT.const 0 0 ρ)
    (RT.mul RT.sin_fst (RT.add (RT.const 0 1 (1 - FamilyGap.b))
      (RT.mul (RT.const 0 0 FamilyGap.b) RT.cos_snd)))
  exact (h.mono (by norm_num) (by norm_num)).congr (fun x y => rfl)

theorem RT.g1 (ρ : ℝ) :
    RT 1 1 (fun x y => ρ * (Real.sin y * (1 - FamilyGap.b + FamilyGap.b * Real.cos x))) := by
  have h := RT.mul (RT.const 0 0 ρ)
    (RT.mul RT.sin_snd (RT.add (RT.const 1 0 (1 - FamilyGap.b))
      (RT.mul (RT.const 0 0 FamilyGap.b) RT.cos_fst)))
  exact (h.mono (by norm_num) (by norm_num)).congr (fun x y => rfl)

theorem p_eq (x y : ℝ) : FamilyGap.p x y = 1 - torusCore x y := by
  unfold FamilyGap.p torusCore
  ring

theorem RT.g2 (ρ : ℝ) : RT 1 1 (fun x y => FamilyGap.p x y - FamilyGap.nu ρ) := by
  have h := RT.add (RT.const 1 1 (1 - FamilyGap.nu ρ)) (RT.mul (RT.const 0 0 (-1)) RT.core)
  refine (h.mono (by norm_num) (by norm_num)).congr (fun x y => ?_)
  show (1 - FamilyGap.nu ρ) + (-1) * torusCore x y = FamilyGap.p x y - FamilyGap.nu ρ
  rw [p_eq]
  ring

theorem H_apply (d : ℕ) (ρ x y : ℝ) (i : Fin 3) :
    H d ρ x y i = mult d ρ x y * FamilyGap.h ρ x y i := by
  rfl

theorem h_apply0 (ρ x y : ℝ) :
    FamilyGap.h ρ x y 0 = ρ * (Real.sin x * (1 - FamilyGap.b + FamilyGap.b * Real.cos y)) := by
  rw [← FamilyGap.q_re]
  rfl

theorem h_apply1 (ρ x y : ℝ) :
    FamilyGap.h ρ x y 1 = ρ * (Real.sin y * (1 - FamilyGap.b + FamilyGap.b * Real.cos x)) := by
  rw [← FamilyGap.q_im]
  rfl

theorem h_apply2 (ρ x y : ℝ) : FamilyGap.h ρ x y 2 = FamilyGap.p x y - FamilyGap.nu ρ := rfl

theorem RT.H0 (d : ℕ) (hd : 1 ≤ d) (ρ : ℝ) : RT d d (fun x y => H d ρ x y 0) :=
  ((RT.mul (RT.mult d hd ρ) (RT.g0 ρ)).mono (by omega) (by omega)).congr (fun x y => by
    rw [H_apply, h_apply0])

theorem RT.H1 (d : ℕ) (hd : 1 ≤ d) (ρ : ℝ) : RT d d (fun x y => H d ρ x y 1) :=
  ((RT.mul (RT.mult d hd ρ) (RT.g1 ρ)).mono (by omega) (by omega)).congr (fun x y => by
    rw [H_apply, h_apply1])

theorem RT.H2 (d : ℕ) (hd : 1 ≤ d) (ρ : ℝ) : RT d d (fun x y => H d ρ x y 2) :=
  ((RT.mul (RT.mult d hd ρ) (RT.g2 ρ)).mono (by omega) (by omega)).congr (fun x y => by
    rw [H_apply, h_apply2])

/-- **Item 1 (range).** For every `d ≥ 1` and `ρ`, every component of `h = (s_d(c) + ε) g_ρ`
has Fourier support in the box `[-d, d]²`, in the form used by `Qgeo.Bernstein`
(main.tex 643: "Since `w` has range one, `h` has range `d`"). -/
theorem H_range (d : ℕ) (hd : 1 ≤ d) (ρ : ℝ) (i : Fin 3) :
    ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ, H d ρ x y i
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re := by
  fin_cases i
  · exact TP.to_box (RT.H0 d hd ρ)
  · exact TP.to_box (RT.H1 d hd ρ)
  · exact TP.to_box (RT.H2 d hd ρ)

/-! ## Basic facts about `ε`, the multiplier and `|g_ρ|` -/

theorem eps_nonneg (d : ℕ) (ρ : ℝ) : 0 ≤ eps d ρ := by
  unfold eps
  positivity

/-- `d = 1`: `ε = 0` (Lean's `x/0 = 0`, since `sin π = 0`). -/
theorem eps_one (ρ : ℝ) : eps 1 ρ = 0 := by
  simp [eps, Real.sin_pi]

/-- `d = 1`: the multiplier is `1` (main.tex 643). -/
theorem mult_one (ρ x y : ℝ) : mult 1 ρ x y = 1 := by
  rw [mult, chebFactor_one_eval, eps_one, add_zero]

theorem eps_eq_mul (d : ℕ) (ρ : ℝ) : eps d ρ = ρ ^ 2 * eps d 1 := by
  unfold eps
  ring

theorem sin_pi_div_pos (d : ℕ) (hd : 2 ≤ d) : 0 < Real.sin (Real.pi / d) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hdpos]
  nlinarith [Real.pi_pos]

theorem eps_mul_sin_sq (d : ℕ) (hd : 2 ≤ d) (ρ : ℝ) :
    eps d ρ * Real.sin (Real.pi / d) ^ 2 = FamilyGap.nu ρ := by
  have hs := (sin_pi_div_pos d hd).ne'
  unfold eps FamilyGap.nu
  field_simp

theorem mult_nonneg (d : ℕ) (hd : 1 ≤ d) (ρ x y : ℝ) : 0 ≤ mult d ρ x y :=
  add_nonneg (chebFactor_nonneg d (by omega) (torusCore_mem_Icc x y)) (eps_nonneg d ρ)

theorem norm_H (d : ℕ) (hd : 1 ≤ d) (ρ x y : ℝ) :
    ‖H d ρ x y‖ = mult d ρ x y * ‖FamilyGap.h ρ x y‖ := by
  rw [H, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mult_nonneg d hd ρ x y)]

theorem torusCore_zero : torusCore 0 0 = 1 := by
  unfold torusCore
  norm_num

/-- **Value at the origin** (main.tex 647): `|h(0)| = (1 + ε) ρ²/2`. -/
theorem norm_H_origin (d : ℕ) (hd : 1 ≤ d) (ρ : ℝ) :
    ‖H d ρ 0 0‖ = (1 + eps d ρ) * (ρ ^ 2 / 2) := by
  rw [norm_H d hd, FamilyGap.norm_h_origin, mult, torusCore_zero,
    chebFactor_eval_one d (by omega)]
  rfl

/-- The sharpened certificate: `64(|q|² - p + p²/2) = coreE ≥ 12 p - 24 p²`. -/
theorem coreE_ge (a c : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    24 * (1 - a * c) - 96 * (1 - a * c) ^ 2 ≤ FamilyGap.coreE a c := by
  have hA : 24 ≤ 121 * c ^ 2 - 18 * c + 25 := by nlinarith [sq_nonneg (11 * c - 9 / 11)]
  have hB : 24 ≤ 25 + 110 * a - 7 * a ^ 2 := by nlinarith [mul_nonneg ha0 (sub_nonneg.2 ha1)]
  have h3 : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
  have h4 : 0 ≤ c * (1 - c) := mul_nonneg hc0 (by linarith)
  have e1 : a * (1 - a) * 24 ≤ a * (1 - a) * (121 * c ^ 2 - 18 * c + 25) :=
    mul_le_mul_of_nonneg_left hA h3
  have e2 : c * (1 - c) * 24 ≤ c * (1 - c) * (25 + 110 * a - 7 * a ^ 2) :=
    mul_le_mul_of_nonneg_left hB h4
  have hu : 1 - a ≤ 1 - a * c := by nlinarith [mul_nonneg ha0 (sub_nonneg.2 hc1)]
  have hv : 1 - c ≤ 1 - a * c := by nlinarith [mul_nonneg hc0 (sub_nonneg.2 ha1)]
  have hu0 : 0 ≤ 1 - a := by linarith
  have hv0 : 0 ≤ 1 - c := by linarith
  have hu2 : (1 - a) ^ 2 ≤ (1 - a * c) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have hv2 : (1 - c) ^ 2 ≤ (1 - a * c) ^ 2 := pow_le_pow_left₀ hv0 hv 2
  have huv : 0 ≤ (1 - a) * (1 - c) := mul_nonneg hu0 hv0
  have hP2 : 0 ≤ (1 - a * c) ^ 2 := sq_nonneg _
  unfold FamilyGap.coreE
  nlinarith

/-- `|q|² - p ≥ (3/16) p - (7/8) p²` on the whole torus. -/
theorem normsq_q_sub_p_ge (x y : ℝ) :
    3 / 16 * FamilyGap.p x y - 7 / 8 * FamilyGap.p x y ^ 2
      ≤ ‖FamilyGap.q x y‖ ^ 2 - FamilyGap.p x y := by
  have e := FamilyGap.gap_certificate x y
  have hc := coreE_ge ((1 + Real.cos x) / 2) ((1 + Real.cos y) / 2)
    (by linarith [Real.neg_one_le_cos x]) (by linarith [Real.cos_le_one x])
    (by linarith [Real.neg_one_le_cos y]) (by linarith [Real.cos_le_one y])
  have hp : FamilyGap.p x y = 2 * (1 - (1 + Real.cos x) / 2 * ((1 + Real.cos y) / 2)) := by
    rw [FamilyGap.p_eq']
    ring
  rw [hp] at e ⊢
  nlinarith

theorem norm_g_sq (ρ x y : ℝ) :
    ‖FamilyGap.h ρ x y‖ ^ 2 = ρ ^ 2 * ‖FamilyGap.q x y‖ ^ 2 + (FamilyGap.p x y - FamilyGap.nu ρ) ^ 2 :=
  FamilyGap.norm_h_sq ρ x y

/-- The global linear lower bound `|g_ρ| ≥ ν + (3/16) p` for `ρ² ≤ 1`. -/
theorem norm_g_ge_lin {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (x y : ℝ) :
    FamilyGap.nu ρ + 3 / 16 * FamilyGap.p x y ≤ ‖FamilyGap.h ρ x y‖ := by
  have hq := normsq_q_sub_p_ge x y
  have hp0 := FamilyGap.p_nonneg x y
  have hρ0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have h1 := mul_le_mul_of_nonneg_left hq hρ0
  have h2 : 0 ≤ (1 - ρ ^ 2) * FamilyGap.p x y ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hsq : (FamilyGap.nu ρ + 3 / 16 * FamilyGap.p x y) ^ 2 ≤ ‖FamilyGap.h ρ x y‖ ^ 2 := by
    rw [norm_g_sq]
    unfold FamilyGap.nu
    nlinarith [sq_nonneg (FamilyGap.p x y)]
  have hl : 0 ≤ FamilyGap.nu ρ + 3 / 16 * FamilyGap.p x y := by
    have := FamilyGap.nu_nonneg ρ
    linarith
  exact (sq_le_sq₀ hl (norm_nonneg _)).1 hsq

/-- `|g_ρ| ≥ p - ν` (third component). -/
theorem norm_g_ge_p (ρ x y : ℝ) : FamilyGap.p x y - FamilyGap.nu ρ ≤ ‖FamilyGap.h ρ x y‖ := by
  have hsq : (FamilyGap.p x y - FamilyGap.nu ρ) ^ 2 ≤ ‖FamilyGap.h ρ x y‖ ^ 2 := by
    rw [norm_g_sq]
    nlinarith [sq_nonneg ρ, sq_nonneg ‖FamilyGap.q x y‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- `|g_ρ| ≤ p + ν + 2ρ` for `ρ ≥ 0`. -/
theorem norm_g_le (ρ : ℝ) (hρ : 0 ≤ ρ) (x y : ℝ) :
    ‖FamilyGap.h ρ x y‖ ≤ FamilyGap.p x y + FamilyGap.nu ρ + 2 * ρ := by
  have hq := FamilyGap.normsq_q_le_two x y
  have hp0 := FamilyGap.p_nonneg x y
  have hn0 := FamilyGap.nu_nonneg ρ
  have hb : 0 ≤ FamilyGap.p x y + FamilyGap.nu ρ + 2 * ρ := by linarith
  refine (sq_le_sq₀ (norm_nonneg _) hb).1 ?_
  rw [norm_g_sq]
  have h1 : ρ ^ 2 * ‖FamilyGap.q x y‖ ^ 2 ≤ ρ ^ 2 * 2 :=
    mul_le_mul_of_nonneg_left hq (sq_nonneg ρ)
  have h2 : (FamilyGap.p x y - FamilyGap.nu ρ) ^ 2 ≤ (FamilyGap.p x y + FamilyGap.nu ρ) ^ 2 := by
    nlinarith [mul_nonneg hp0 hn0]
  nlinarith [mul_nonneg hρ (add_nonneg hp0 hn0)]

/-! ## Item 3 of the proof: the three regions, as pure real inequalities -/

/-- Core (`p ≤ 1/(2K)`): `(1 + ε)ν + p(3/32 - Kν) ≤ (s + ε)|g|`. -/
theorem region_core {S ε G P ν K : ℝ} (hP : 0 ≤ P) (hν : 0 ≤ ν) (hε : 0 ≤ ε)
    (hS : 1 - S ≤ K * P) (hKP : K * P ≤ 1 / 2) (hG : ν + 3 / 16 * P ≤ G) :
    (1 + ε) * ν + P * (3 / 32 - K * ν) ≤ (S + ε) * G := by
  have hS2 : 1 / 2 ≤ S := by linarith
  have h1 : (S + ε) * (ν + 3 / 16 * P) ≤ (S + ε) * G := mul_le_mul_of_nonneg_left hG (by linarith)
  have h2 : (1 - S) * ν ≤ K * P * ν := mul_le_mul_of_nonneg_right hS hν
  have h4 : 3 / 16 * P * (1 / 2) ≤ 3 / 16 * P * (S + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- Outer region (`s ≥ η`, `p ≥ P₁`): `(1 + ε)ν < (s + ε)|g|`. -/
theorem region_outer {S ε G P ν η P₁ : ℝ} (hν : 0 ≤ ν) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hη : η ≤ S) (hη0 : 0 ≤ η) (hP : P₁ ≤ P) (hG : P - ν ≤ G) (hνP : ν ≤ P₁ / 2)
    (hνη : 4 * ν < η * P₁) : (1 + ε) * ν < (S + ε) * G := by
  have hP1 : 0 ≤ P₁ := by linarith
  have hG2 : P₁ / 2 ≤ G := by linarith
  have h1 : η * (P₁ / 2) ≤ (S + ε) * G := mul_le_mul (by linarith) hG2 (by linarith) (by linarith)
  have h2 : ε * ν ≤ 1 * ν := mul_le_mul_of_nonneg_right hε1 hν
  nlinarith

/-- Near the zeros of `s_d` (`s < η`, hence `p ≥ (3/2) sin²(π/d)`): `(1 + ε)ν < ε(p - ν)`, using
`ε sin²(π/d) = ν` and `ε < 1/4`. -/
theorem region_zeros {S ε G P ν σ : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε) (hε4 : 4 * ε < 1)
    (hS : 0 ≤ S) (hσ : ε * σ = ν) (hP : 3 / 2 * σ ≤ P) (hG : P - ν ≤ G) (hG0 : 0 ≤ G) :
    (1 + ε) * ν < (S + ε) * G := by
  have h1 : ε * (3 / 2 * σ) ≤ ε * P := mul_le_mul_of_nonneg_left hP hε
  have h2 : ε * (P - ν) ≤ ε * G := mul_le_mul_of_nonneg_left hG hε
  have h3 : 0 ≤ S * G := mul_nonneg hS hG0
  have h4 : 0 < ν * (1 - 4 * ε) := mul_pos hν (by linarith)
  nlinarith

/-! ## Item 3 of the proof assembled: the minimum -/

/-- Pointwise lower bound for `d ≥ 2`, with `ρ₀` depending only on `d`. -/
theorem pointwise_ge (d : ℕ) (hd : 2 ≤ d) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ x y : ℝ,
      (1 + eps d ρ) * FamilyGap.nu ρ ≤ ‖H d ρ x y‖ ∧
      (0 < FamilyGap.p x y → (1 + eps d ρ) * FamilyGap.nu ρ < ‖H d ρ x y‖) := by
  obtain ⟨K, hK⟩ := chebFactor_core d (by omega)
  obtain ⟨K', hK'1, hKK'⟩ : ∃ K' : ℝ, 1 ≤ K' ∧ K ≤ K' :=
    ⟨max K 1, le_max_right _ _, le_max_left _ _⟩
  have hK'0 : 0 < K' := by linarith
  have hs := sin_pi_div_pos d hd
  have hσ : 0 < Real.sin (Real.pi / d) ^ 2 := pow_pos hs 2
  obtain ⟨η, hη, hηp⟩ := chebFactor_small_near_zeros d hd
    (δ := Real.sin (Real.pi / d) ^ 2 / 2) (half_pos hσ)
  obtain ⟨η', hη'0, hη'1, hη'η⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ 1 ∧ η' ≤ η :=
    ⟨min η 1, lt_min hη one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨P₁, hP₁0, hKP₁⟩ : ∃ P₁ : ℝ, 0 < P₁ ∧ K' * P₁ = 1 / 2 :=
    ⟨1 / (2 * K'), div_pos one_pos (by linarith), by field_simp⟩
  have hηP : η' * P₁ ≤ P₁ := mul_le_of_le_one_left hP₁0.le hη'1
  have hηP0 : 0 < η' * P₁ := mul_pos hη'0 hP₁0
  obtain ⟨ρ₀, hρ₀pos, hρ₀1, hρ₀a, hρ₀b, hρ₀c⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
      ρ₀ * (32 * K') ≤ 3 ∧ 8 * ρ₀ ≤ η' * P₁ ∧ 8 * ρ₀ ≤ Real.sin (Real.pi / d) ^ 2 := by
    refine ⟨min 1 (min (3 / (32 * K')) (min (η' * P₁ / 8) (Real.sin (Real.pi / d) ^ 2 / 8))),
      lt_min one_pos (lt_min (div_pos (by norm_num) (by linarith))
        (lt_min (div_pos hηP0 (by norm_num)) (div_pos hσ (by norm_num)))),
      min_le_left _ _, ?_, ?_, ?_⟩
    · have h : min 1 (min (3 / (32 * K')) (min (η' * P₁ / 8) (Real.sin (Real.pi / d) ^ 2 / 8)))
          ≤ 3 / (32 * K') := (min_le_right _ _).trans (min_le_left _ _)
      exact (le_div_iff₀ (by linarith : (0 : ℝ) < 32 * K')).1 h
    · have h : min 1 (min (3 / (32 * K')) (min (η' * P₁ / 8) (Real.sin (Real.pi / d) ^ 2 / 8)))
          ≤ η' * P₁ / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    · have h : min 1 (min (3 / (32 * K')) (min (η' * P₁ / 8) (Real.sin (Real.pi / d) ^ 2 / 8)))
          ≤ Real.sin (Real.pi / d) ^ 2 / 8 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
  refine ⟨ρ₀, hρ₀pos, hρ₀1, fun ρ hρ hρρ₀ x y => ?_⟩
  -- the size of `ν`
  have hρ1 : ρ ≤ 1 := hρρ₀.trans hρ₀1
  have hρsq : ρ ^ 2 ≤ ρ := by nlinarith
  have hρsq1 : ρ ^ 2 ≤ 1 := by linarith
  have hν : FamilyGap.nu ρ = ρ ^ 2 / 2 := rfl
  have hν0 : 0 < FamilyGap.nu ρ := by rw [hν]; positivity
  have hνρ : FamilyGap.nu ρ ≤ ρ₀ / 2 := by rw [hν]; linarith
  have hεσ : eps d ρ * Real.sin (Real.pi / d) ^ 2 = FamilyGap.nu ρ := eps_mul_sin_sq d hd ρ
  have hε0 := eps_nonneg d ρ
  have hεsmall : eps d ρ ≤ 1 / 8 := by
    by_contra hc
    push Not at hc
    have : Real.sin (Real.pi / d) ^ 2 / 8 < eps d ρ * Real.sin (Real.pi / d) ^ 2 := by
      nlinarith
    linarith
  have hKν : K' * FamilyGap.nu ρ < 3 / 32 := by
    have h2 : K' * FamilyGap.nu ρ ≤ K' * (ρ₀ / 2) := mul_le_mul_of_nonneg_left hνρ hK'0.le
    linarith
  -- the point
  have hc := torusCore_mem_Icc x y
  have hP := p_eq x y
  have hP0 := FamilyGap.p_nonneg x y
  have hS0 := chebFactor_nonneg d (by omega) hc
  have hGl := norm_g_ge_lin hρsq1 x y
  have hGp := norm_g_ge_p ρ x y
  have hG0 : 0 ≤ ‖FamilyGap.h ρ x y‖ := norm_nonneg _
  have hHn : ‖H d ρ x y‖
      = ((chebFactor d).eval (torusCore x y) + eps d ρ) * ‖FamilyGap.h ρ x y‖ :=
    norm_H d (by omega) ρ x y
  rw [hHn]
  by_cases hreg : FamilyGap.p x y ≤ P₁
  · -- core
    have hS1 : 1 - (chebFactor d).eval (torusCore x y) ≤ K' * FamilyGap.p x y := by
      have habs := hK _ hc
      have h1 : 1 - (chebFactor d).eval (torusCore x y) ≤ K * (1 - torusCore x y) := by
        have := neg_abs_le ((chebFactor d).eval (torusCore x y) - 1)
        linarith
      rw [← hP] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hKK' hP0)
    have hKP : K' * FamilyGap.p x y ≤ 1 / 2 := by
      rw [← hKP₁]
      exact mul_le_mul_of_nonneg_left hreg hK'0.le
    have key := region_core hP0 hν0.le hε0 hS1 hKP hGl
    have hpos : 0 ≤ FamilyGap.p x y * (3 / 32 - K' * FamilyGap.nu ρ) :=
      mul_nonneg hP0 (by linarith)
    refine ⟨by linarith, fun hp => ?_⟩
    have : 0 < FamilyGap.p x y * (3 / 32 - K' * FamilyGap.nu ρ) := mul_pos hp (by linarith)
    linarith
  · push Not at hreg
    have strict : (1 + eps d ρ) * FamilyGap.nu ρ
        < ((chebFactor d).eval (torusCore x y) + eps d ρ) * ‖FamilyGap.h ρ x y‖ := by
      by_cases hS : η' ≤ (chebFactor d).eval (torusCore x y)
      · exact region_outer hν0.le hε0 (by linarith) hS hη'0.le hreg.le hGp (by linarith)
          (by linarith)
      · push Not at hS
        have hlt : (chebFactor d).eval (torusCore x y) < η := lt_of_lt_of_le hS hη'η
        have hz := (hηp _ hc hlt).2
        rw [← hP] at hz
        exact region_zeros hν0 hε0 (by linarith) hS0 hεσ (by linarith) hGp hG0
    exact ⟨strict.le, fun _ => strict⟩

/-- **Item 3 of the proof (the minimum), main.tex 647.** For every `d ≥ 1` there is `ρ₀ > 0`
such that for `0 < ρ ≤ ρ₀` the minimum of `|h|` over the torus is exactly `(1 + ε) ρ²/2`,
attained at `k = 0`, and `|h| > (1 + ε) ρ²/2` wherever `p ≠ 0` (i.e. off the lattice
`2πℤ²`). For `d = 1`, `ρ₀ = 1`. -/
theorem min_H (d : ℕ) (hd : 1 ≤ d) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      IsLeast (range (Hnorm d ρ)) ((1 + eps d ρ) * (ρ ^ 2 / 2)) ∧
      ∀ x y : ℝ, FamilyGap.p x y ≠ 0 → (1 + eps d ρ) * (ρ ^ 2 / 2) < ‖H d ρ x y‖ := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · -- d = 1
    have hd1' : d = 1 := by omega
    subst hd1'
    refine ⟨1, one_pos, le_rfl, fun ρ hρ hρ1 => ?_⟩
    have hρsq1 : ρ ^ 2 ≤ 1 := by nlinarith
    have hval : ∀ x y : ℝ, ‖H 1 ρ x y‖ = ‖FamilyGap.h ρ x y‖ := by
      intro x y
      rw [norm_H 1 le_rfl, mult_one, one_mul]
    rw [eps_one, add_zero, one_mul]
    refine ⟨⟨⟨(0, 0), ?_⟩, ?_⟩, ?_⟩
    · have := norm_H_origin 1 le_rfl ρ
      rw [eps_one, add_zero, one_mul] at this
      exact this
    · rintro _ ⟨z, rfl⟩
      show ρ ^ 2 / 2 ≤ ‖H 1 ρ z.1 z.2‖
      rw [hval]
      have := norm_g_ge_lin hρsq1 z.1 z.2
      have := FamilyGap.p_nonneg z.1 z.2
      have hν : FamilyGap.nu ρ = ρ ^ 2 / 2 := rfl
      linarith
    · intro x y hp
      rw [hval]
      have := norm_g_ge_lin hρsq1 x y
      have hp0 := FamilyGap.p_nonneg x y
      have hp' : 0 < FamilyGap.p x y := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hν : FamilyGap.nu ρ = ρ ^ 2 / 2 := rfl
      linarith
  · obtain ⟨ρ₀, hρ₀, hρ₀1, hall⟩ := pointwise_ge d hd2
    refine ⟨ρ₀, hρ₀, hρ₀1, fun ρ hρ hρρ₀ => ⟨⟨⟨(0, 0), norm_H_origin d hd ρ⟩, ?_⟩, ?_⟩⟩
    · rintro _ ⟨z, rfl⟩
      exact (hall ρ hρ hρρ₀ z.1 z.2).1
    · intro x y hp
      have hp' : 0 < FamilyGap.p x y := lt_of_le_of_ne (FamilyGap.p_nonneg x y) (Ne.symm hp)
      exact (hall ρ hρ hρρ₀ x y).2 hp'

/-- The minimum as a number: `min |h| = (1 + ε) ρ²/2` for `0 < ρ ≤ ρ₀`. -/
theorem Hmin_eq (d : ℕ) (hd : 1 ≤ d) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      Hmin d ρ = (1 + eps d ρ) * (ρ ^ 2 / 2) := by
  obtain ⟨ρ₀, hρ₀, hρ₀1, hall⟩ := min_H d hd
  exact ⟨ρ₀, hρ₀, hρ₀1, fun ρ hρ hρρ₀ => (hall ρ hρ hρρ₀).1.csInf_eq⟩

/-! ## `d = 2` with an explicit `ρ₀ = 1/4` (non-vacuity) -/

theorem chebFactor_two_eval (c : ℝ) : (chebFactor 2).eval c = (1 + c) / 2 := by
  rcases eq_or_ne c 1 with h | h
  · rw [h, chebFactor_eval_one 2 (by norm_num)]
    norm_num
  · have e := chebFactor_eval 2 c
    have hT : (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval c = 2 * c ^ 2 - 1 := by
      simp [Polynomial.Chebyshev.T_two]
    rw [hT] at e
    have h1 : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have : (1 - c) * (chebFactor 2).eval c = (1 - c) * ((1 + c) / 2) := by
      rw [e]
      push_cast
      ring
    exact mul_left_cancel₀ h1 this

theorem eps_two (ρ : ℝ) : eps 2 ρ = ρ ^ 2 / 2 := by
  have : Real.sin (Real.pi / ((2 : ℕ) : ℝ)) = 1 := by
    rw [Nat.cast_ofNat, Real.sin_pi_div_two]
  unfold eps
  rw [this]
  ring

/-- **Explicit `ρ₀` for `d = 2`**: for `0 < ρ ≤ 1/4`, `min |h| = (1 + ε) ρ²/2` with
`ε = ρ²/2`. Here `s_2(c) = (1 + c)/2 = 1 - p/2`. -/
theorem min_H_two {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    IsLeast (range (Hnorm 2 ρ)) ((1 + eps 2 ρ) * (ρ ^ 2 / 2)) := by
  refine ⟨⟨(0, 0), norm_H_origin 2 (by norm_num) ρ⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  show (1 + eps 2 ρ) * (ρ ^ 2 / 2) ≤ ‖H 2 ρ z.1 z.2‖
  have hρsq1 : ρ ^ 2 ≤ 1 := by nlinarith
  rw [norm_H 2 (by norm_num), mult, chebFactor_two_eval, eps_two]
  have hP := p_eq z.1 z.2
  have hP0 := FamilyGap.p_nonneg z.1 z.2
  have hP2 := FamilyGap.p_le_two z.1 z.2
  have hGl := norm_g_ge_lin hρsq1 z.1 z.2
  have hGp := norm_g_ge_p ρ z.1 z.2
  have hν : FamilyGap.nu ρ = ρ ^ 2 / 2 := rfl
  have hS : (1 + torusCore z.1 z.2) / 2 = 1 - FamilyGap.p z.1 z.2 / 2 := by rw [hP]; ring
  rw [hS]
  set P := FamilyGap.p z.1 z.2
  set G := ‖FamilyGap.h ρ z.1 z.2‖
  set ν := ρ ^ 2 / 2 with hνdef
  have hν0 : 0 < ν := by rw [hνdef]; positivity
  have hνs : ν ≤ 1 / 32 := by rw [hνdef]; nlinarith
  rw [hν] at hGl hGp
  have hm : 0 ≤ 1 - P / 2 + ν := by linarith
  by_cases hreg : P ≤ 1
  · have h1 : (1 - P / 2 + ν) * (ν + 3 / 16 * P) ≤ (1 - P / 2 + ν) * G :=
      mul_le_mul_of_nonneg_left hGl hm
    have k1 := mul_nonneg hP0 (sub_nonneg.2 hreg)
    have k2 := mul_nonneg hP0 (sub_nonneg.2 hνs)
    nlinarith
  · push Not at hreg
    have h1 : (1 - P / 2 + ν) * (P - ν) ≤ (1 - P / 2 + ν) * G :=
      mul_le_mul_of_nonneg_left hGp hm
    have k1 := mul_nonneg (sub_nonneg.2 hreg.le) (sub_nonneg.2 hP2)
    have k2 := mul_nonneg (sub_nonneg.2 hP2)
      (show 0 ≤ 1 / 2 - ν / 2 - 2 * ν ^ 2 by nlinarith)
    have k3 := mul_nonneg (sub_nonneg.2 hreg.le) (show 0 ≤ ν - 2 * ν ^ 2 by nlinarith)
    nlinarith

/-- Non-vacuity of `min_H` at `d = 2`: the explicit `ρ₀ = 1/4` is positive, the family member
`H 2 (1/4)` exists, and its minimum is `(1 + ε) ρ²/2`. -/
theorem nonvacuous_two :
    (0 : ℝ) < 1 / 4 ∧ IsLeast (range (Hnorm 2 (1 / 4))) ((1 + eps 2 (1 / 4)) * ((1 / 4) ^ 2 / 2)) :=
  ⟨by norm_num, min_H_two (by norm_num) le_rfl⟩

example : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ IsLeast (range (Hnorm 3 ρ₀)) ((1 + eps 3 ρ₀) * (ρ₀ ^ 2 / 2)) := by
  obtain ⟨ρ₀, hρ₀, -, hall⟩ := min_H 3 (by norm_num)
  exact ⟨ρ₀, hρ₀, (hall ρ₀ hρ₀ le_rfl).1⟩

/-! ## Item 2 of the proof: the maximum -/

/-- Bounds on `|h|`: for `0 < ρ ≤ 1`, `|h| ≤ 2/d² + Cρ` everywhere and
`|h(π/d, 0)| ≥ 2/d² - Cρ`. -/
theorem norm_H_bounds (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ x y : ℝ, ‖H d ρ x y‖ ≤ 2 / (d : ℝ) ^ 2 + C * ρ) ∧
      2 / (d : ℝ) ^ 2 - C * ρ ≤ ‖H d ρ (Real.pi / d) 0‖ := by
  obtain ⟨K, hK⟩ := chebFactor_core d (by omega)
  obtain ⟨K', hK'1, hKK'⟩ : ∃ K' : ℝ, 1 ≤ K' ∧ K ≤ K' :=
    ⟨max K 1, le_max_right _ _, le_max_left _ _⟩
  have he1 := eps_nonneg d 1
  -- `s_d ≤ 1 + 2K'` on `[-1, 1]`
  have hSle : ∀ c ∈ Icc (-1 : ℝ) 1, (chebFactor d).eval c ≤ 1 + 2 * K' := by
    intro c hc
    have h1 := (le_abs_self _).trans (hK c hc)
    have h2 : K * (1 - c) ≤ K' * (1 - c) := mul_le_mul_of_nonneg_right hKK' (by linarith [hc.2])
    have h3 : K' * (1 - c) ≤ K' * 2 := mul_le_mul_of_nonneg_left (by linarith [hc.1]) (by linarith)
    linarith
  refine ⟨2 * eps d 1 + 3 * (1 + 2 * K' + eps d 1), by linarith, fun ρ hρ hρ1 => ⟨?_, ?_⟩⟩
  · intro x y
    have hc := torusCore_mem_Icc x y
    have hS0 := chebFactor_nonneg d (by omega) hc
    have hS1 := hSle _ hc
    have hε : eps d ρ ≤ ρ * eps d 1 := by
      rw [eps_eq_mul d ρ]
      exact mul_le_mul_of_nonneg_right (by nlinarith) he1
    have hε1 : eps d ρ ≤ eps d 1 := by nlinarith
    have hε0 := eps_nonneg d ρ
    have hmax := chebFactor_shift_max d hε0 hc
    rw [← p_eq] at hmax
    have hG := norm_g_le ρ hρ.le x y
    have hν : FamilyGap.nu ρ ≤ ρ / 2 := by
      show ρ ^ 2 / 2 ≤ ρ / 2
      nlinarith
    rw [norm_H d hd, mult]
    have hm0 : 0 ≤ (chebFactor d).eval (torusCore x y) + eps d ρ := by linarith
    have h1 := mul_le_mul_of_nonneg_left hG hm0
    have h2 : ((chebFactor d).eval (torusCore x y) + eps d ρ) * (FamilyGap.nu ρ + 2 * ρ)
        ≤ (1 + 2 * K' + eps d 1) * (ρ / 2 + 2 * ρ) :=
      mul_le_mul (by linarith) (by linarith) (by linarith [FamilyGap.nu_nonneg ρ]) (by linarith)
    have h5 : 0 ≤ ρ * (1 + 2 * K' + eps d 1) := mul_nonneg hρ.le (by linarith)
    nlinarith
  · have hc := torusCore_mem_Icc (Real.pi / d) 0
    have hS0 := chebFactor_nonneg d (by omega) hc
    have hS1 := hSle _ hc
    have heq := chebFactor_mul_cos_pi_div d (by omega)
    rw [← torusCore_fst, ← p_eq] at heq
    have hG := norm_g_ge_p ρ (Real.pi / d) 0
    have hε0 := eps_nonneg d ρ
    have hGn : 0 ≤ ‖FamilyGap.h ρ (Real.pi / d) 0‖ := norm_nonneg _
    have hν : FamilyGap.nu ρ ≤ ρ / 2 := by
      show ρ ^ 2 / 2 ≤ ρ / 2
      nlinarith
    rw [norm_H d hd, mult]
    have h1 := mul_le_mul_of_nonneg_left hG hS0
    have h2 : (chebFactor d).eval (torusCore (Real.pi / d) 0) * FamilyGap.nu ρ
        ≤ (1 + 2 * K') * (ρ / 2) :=
      mul_le_mul hS1 hν (FamilyGap.nu_nonneg ρ) (by linarith)
    have h3 : 0 ≤ eps d ρ * ‖FamilyGap.h ρ (Real.pi / d) 0‖ := mul_nonneg hε0 hGn
    have h4 : 0 ≤ ρ * (5 * eps d 1 + 5 * K' + 5 / 2) := mul_nonneg hρ.le (by linarith)
    nlinarith

/-! ### The maximum is attained (periodicity and compactness) -/

theorem continuous_Hnorm (d : ℕ) (hd : 1 ≤ d) (ρ : ℝ) : Continuous (Hnorm d ρ) := by
  have hc : Continuous (fun z : ℝ × ℝ => torusCore z.1 z.2) := by
    unfold torusCore
    fun_prop
  have e : Hnorm d ρ = fun z : ℝ × ℝ =>
      ((chebFactor d).eval (torusCore z.1 z.2) + eps d ρ) * FamilyGap.hnorm ρ z := by
    funext z
    exact norm_H d hd ρ z.1 z.2
  rw [e]
  exact (((chebFactor d).continuous.comp hc).add continuous_const).mul
    (FamilyGap.continuous_hnorm ρ)

theorem Hnorm_add_left (d : ℕ) (ρ x y : ℝ) :
    Hnorm d ρ (x + 2 * Real.pi, y) = Hnorm d ρ (x, y) := by
  simp only [Hnorm, H, mult, torusCore, Real.cos_add_two_pi, FamilyGap.h_add_left]

theorem Hnorm_add_right (d : ℕ) (ρ x y : ℝ) :
    Hnorm d ρ (x, y + 2 * Real.pi) = Hnorm d ρ (x, y) := by
  simp only [Hnorm, H, mult, torusCore, Real.cos_add_two_pi, FamilyGap.h_add_right]

/-- `max |h|` over the torus is attained, so `Hmax` (an `sSup`) is a maximum. -/
theorem Hmax_isGreatest (d : ℕ) (hd : 1 ≤ d) (ρ : ℝ) :
    IsGreatest (range (Hnorm d ρ)) (Hmax d ρ) := by
  have hK : IsCompact (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨z0, -, hmax⟩ := hK.exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, Real.two_pi_pos.le⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩
    (continuous_Hnorm d hd ρ).continuousOn
  have hz : IsGreatest (range (Hnorm d ρ)) (Hnorm d ρ z0) := by
    refine ⟨⟨z0, rfl⟩, ?_⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have hpx : Function.Periodic (fun t => Hnorm d ρ (t, y)) (2 * Real.pi) :=
      fun t => Hnorm_add_left d ρ t y
    obtain ⟨x', hx', hxe⟩ := hpx.exists_mem_Ico₀ Real.two_pi_pos x
    have hpy : Function.Periodic (fun t => Hnorm d ρ (x', t)) (2 * Real.pi) :=
      fun t => Hnorm_add_right d ρ x' t
    obtain ⟨y', hy', hye⟩ := hpy.exists_mem_Ico₀ Real.two_pi_pos y
    have hmem : (x', y') ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) :=
      ⟨Ico_subset_Icc_self hx', Ico_subset_Icc_self hy'⟩
    calc Hnorm d ρ (x, y) = Hnorm d ρ (x', y) := hxe
      _ = Hnorm d ρ (x', y') := hye
      _ ≤ Hnorm d ρ z0 := isMaxOn_iff.mp hmax _ hmem
  unfold Hmax
  rw [hz.csSup_eq]
  exact hz

/-- **Item 2 of the proof (the maximum), main.tex 646.** For every `d ≥ 1` there is `C` with
`|max |h| - 2/d²| ≤ C ρ` for `0 < ρ ≤ 1`. -/
theorem max_H (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → |Hmax d ρ - 2 / (d : ℝ) ^ 2| ≤ C * ρ := by
  obtain ⟨C, hC, hall⟩ := norm_H_bounds d hd
  refine ⟨C, hC, fun ρ hρ hρ1 => ?_⟩
  obtain ⟨hup, hlo⟩ := hall ρ hρ hρ1
  have hbdd : BddAbove (range (Hnorm d ρ)) := by
    refine ⟨2 / (d : ℝ) ^ 2 + C * ρ, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hup z.1 z.2
  have h1 : Hmax d ρ ≤ 2 / (d : ℝ) ^ 2 + C * ρ := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨z, rfl⟩
    exact hup z.1 z.2
  have h2 : 2 / (d : ℝ) ^ 2 - C * ρ ≤ Hmax d ρ :=
    hlo.trans (le_csSup hbdd ⟨(Real.pi / d, 0), rfl⟩)
  rw [abs_le]
  constructor <;> linarith

/-- `max |h| → 2/d²` as `ρ → 0⁺`. -/
theorem max_H_tendsto (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (Hmax d) (𝓝[>] 0) (𝓝 (2 / (d : ℝ) ^ 2)) := by
  obtain ⟨C, hC, hall⟩ := max_H d hd
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hlo : Tendsto (fun ρ : ℝ => 2 / (d : ℝ) ^ 2 - C * ρ) (𝓝[>] 0) (𝓝 (2 / (d : ℝ) ^ 2)) := by
    have : Tendsto (fun ρ : ℝ => 2 / (d : ℝ) ^ 2 - C * ρ) (𝓝 0)
        (𝓝 (2 / (d : ℝ) ^ 2 - C * 0)) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0)
    rw [mul_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun ρ : ℝ => 2 / (d : ℝ) ^ 2 + C * ρ) (𝓝[>] 0) (𝓝 (2 / (d : ℝ) ^ 2)) := by
    have : Tendsto (fun ρ : ℝ => 2 / (d : ℝ) ^ 2 + C * ρ) (𝓝 0)
        (𝓝 (2 / (d : ℝ) ^ 2 + C * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    rw [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with ρ hρ
    have := abs_le.1 (hall ρ hρ.1 hρ.2.le)
    linarith [this.1]
  · filter_upwards [hev] with ρ hρ
    have := abs_le.1 (hall ρ hρ.1 hρ.2.le)
    linarith [this.2]

/-! ## Item 4: the gap ratio -/

/-- **Item 4, main.tex 648**: `r(ρ) / (ρ² d²/4) → 1` as `ρ → 0⁺`, for every `d ≥ 1`. -/
theorem ratio_tendsto (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun ρ => rD d ρ / (ρ ^ 2 * (d : ℝ) ^ 2 / 4)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨ρ₀, hρ₀, hρ₀1, hmin⟩ := min_H d hd
  obtain ⟨C, -, hall⟩ := norm_H_bounds d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
  have h2d : (2 / (d : ℝ) ^ 2) ≠ 0 := div_ne_zero two_ne_zero (pow_ne_zero 2 hdne)
  have hM := max_H_tendsto d hd
  have hε : Tendsto (fun ρ => eps d ρ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ρ : ℝ => ρ ^ 2 * eps d 1) (𝓝 0) (𝓝 (0 ^ 2 * eps d 1)) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    rw [zero_pow two_ne_zero, zero_mul] at this
    refine (this.mono_left nhdsWithin_le_nhds).congr (fun ρ => ?_)
    rw [eps_eq_mul d ρ]
  have hnum : Tendsto (fun ρ => (1 + eps d ρ) * (2 / (d : ℝ) ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 + 0) * (2 / (d : ℝ) ^ 2))) :=
    (tendsto_const_nhds.add hε).mul tendsto_const_nhds
  have hlim := hnum.div hM h2d
  rw [add_zero, one_mul, div_self h2d] at hlim
  refine hlim.congr' ?_
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo (0 : ℝ) ρ₀ := Ioo_mem_nhdsGT hρ₀
  filter_upwards [hev] with ρ hρ
  show (1 + eps d ρ) * (2 / (d : ℝ) ^ 2) / Hmax d ρ = rD d ρ / (ρ ^ 2 * (d : ℝ) ^ 2 / 4)
  obtain ⟨hleast, -⟩ := hmin ρ hρ.1 hρ.2.le
  have hHmin : Hmin d ρ = (1 + eps d ρ) * (ρ ^ 2 / 2) := hleast.csInf_eq
  have hε0 := eps_nonneg d ρ
  have hρpos := hρ.1
  have hpos : 0 < (1 + eps d ρ) * (ρ ^ 2 / 2) := mul_pos (by linarith) (by positivity)
  -- `max |h| ≥ |h(0)| > 0`
  obtain ⟨hup, -⟩ := hall ρ hρ.1 (hρ.2.le.trans hρ₀1)
  have hbdd : BddAbove (range (Hnorm d ρ)) := by
    refine ⟨2 / (d : ℝ) ^ 2 + C * ρ, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hup z.1 z.2
  have h0le : Hnorm d ρ (0, 0) ≤ Hmax d ρ := le_csSup hbdd ⟨(0, 0), rfl⟩
  have h0 : Hnorm d ρ (0, 0) = (1 + eps d ρ) * (ρ ^ 2 / 2) := norm_H_origin d hd ρ
  have hMpos : 0 < Hmax d ρ := by linarith
  have hMne : Hmax d ρ ≠ 0 := hMpos.ne'
  have hρ0 : ρ ≠ 0 := hρpos.ne'
  unfold rD
  rw [hHmin]
  field_simp
  ring

/-! ## Non-vacuity of the hypotheses of `max_H` and `H_range` (`d = 2`, `ρ = 1/2`) -/

example : ∃ C : ℝ, |Hmax 2 (1 / 2) - 2 / ((2 : ℕ) : ℝ) ^ 2| ≤ C * (1 / 2) := by
  obtain ⟨C, -, hC⟩ := max_H 2 (by norm_num)
  exact ⟨C, hC (1 / 2) (by norm_num) (by norm_num)⟩

example : ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ, H 2 (1 / 2) x y 2
    = ∑ m ∈ Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), ∑ n ∈ Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ),
      (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re :=
  H_range 2 (by norm_num) (1 / 2) 2

end Qgeo.RangeDFamily

#print axioms Qgeo.RangeDFamily.H_range
#print axioms Qgeo.RangeDFamily.norm_H_origin
#print axioms Qgeo.RangeDFamily.min_H
#print axioms Qgeo.RangeDFamily.Hmin_eq
#print axioms Qgeo.RangeDFamily.min_H_two
#print axioms Qgeo.RangeDFamily.nonvacuous_two
#print axioms Qgeo.RangeDFamily.max_H
#print axioms Qgeo.RangeDFamily.max_H_tendsto
#print axioms Qgeo.RangeDFamily.ratio_tendsto
#print axioms Qgeo.RangeDFamily.pointwise_ge
#print axioms Qgeo.RangeDFamily.norm_g_ge_lin
#print axioms Qgeo.RangeDFamily.norm_H_bounds
#print axioms Qgeo.RangeDFamily.Hmax_isGreatest
