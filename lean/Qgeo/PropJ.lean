import Qgeo.PropJDefs
import Qgeo.PropJAlg

/-!
# Proposition J

`J(b)/π = 23/40 - (22/15) b + (32/15) b²` for every real `b`, and `J(11/32) = 31π/96`, for the
`J` of `PropJDefs.lean`.

Route (no residues, no improper integral):
1. Off `k_x = 0` the `deriv` integrand equals `RP b (cos k_x) (cos k_y)` (`dens_eq`).
2. Fubini (`integrable_prod_iff`, `setIntegral_prod`), with the slices at `k_x ≠ 0` continuous.
3. Inner integral by an explicit antiderivative on `[-π, π]`; its `1/p` part is
   `y + 2 arctan(r sin y/(1 - r cos y))`, differentiable everywhere (`inner_integral`).
4. Outer integral by an explicit antiderivative on `[0, π]` and evenness (`outer_integral`).
-/

noncomputable section

namespace Qgeo.PropJ

open Complex MeasureTheory Set

/-! ## Step 1: the integrand -/

/-- Real part of `q_b`. -/
def qr (b x y : ℝ) : ℝ := (1 - b) * Real.sin x + b * (Real.sin x * Real.cos y)

/-- Imaginary part of `q_b`. -/
def qi (b x y : ℝ) : ℝ := (1 - b) * Real.sin y + b * (Real.sin y * Real.cos x)

theorem q_div_eq (b x y : ℝ) :
    q b x y / (p x y : ℂ) = ((qr b x y / p x y : ℝ) : ℂ) + I * ((qi b x y / p x y : ℝ) : ℂ) := by
  simp only [q, qr, qi]; push_cast; ring

theorem p_eq_pP (x y : ℝ) : p x y = pP (Real.cos x) (Real.cos y) := by unfold p pP; ring

theorem hasDerivAt_p_x (x y : ℝ) :
    HasDerivAt (fun s => p s y) ((Real.sin x + Real.sin x * Real.cos y) / 2) x := by
  have h1 := Real.hasDerivAt_cos x
  have := ((hasDerivAt_const x (3 / 2 : ℝ)).sub ((h1.add_const (Real.cos y)).div_const 2)).sub
    ((h1.mul_const (Real.cos y)).div_const 2)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_p_y (x y : ℝ) :
    HasDerivAt (fun s => p x s) ((Real.sin y + Real.sin y * Real.cos x) / 2) y := by
  have h1 := Real.hasDerivAt_cos y
  have := ((hasDerivAt_const y (3 / 2 : ℝ)).sub ((h1.const_add (Real.cos x)).div_const 2)).sub
    ((h1.const_mul (Real.cos x)).div_const 2)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_qr_x (b x y : ℝ) :
    HasDerivAt (fun s => qr b s y) ((1 - b) * Real.cos x + b * (Real.cos x * Real.cos y)) x :=
  ((Real.hasDerivAt_sin x).const_mul (1 - b)).add
    (((Real.hasDerivAt_sin x).mul_const (Real.cos y)).const_mul b)

theorem hasDerivAt_qi_x (b x y : ℝ) :
    HasDerivAt (fun s => qi b s y) (-(b * (Real.sin y * Real.sin x))) x := by
  have := (hasDerivAt_const x ((1 - b) * Real.sin y)).add
    (((Real.hasDerivAt_cos x).const_mul (Real.sin y)).const_mul b)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_qr_y (b x y : ℝ) :
    HasDerivAt (fun s => qr b x s) (-(b * (Real.sin x * Real.sin y))) y := by
  have := (hasDerivAt_const y ((1 - b) * Real.sin x)).add
    (((Real.hasDerivAt_cos y).const_mul (Real.sin x)).const_mul b)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_qi_y (b x y : ℝ) :
    HasDerivAt (fun s => qi b x s) ((1 - b) * Real.cos y + b * (Real.cos y * Real.cos x)) y :=
  ((Real.hasDerivAt_sin y).const_mul (1 - b)).add
    (((Real.hasDerivAt_sin y).mul_const (Real.cos x)).const_mul b)

theorem norm_aux (a c d e : ℝ) :
    ‖(((a : ℂ) + I * (c : ℂ)) - I * ((d : ℂ) + I * (e : ℂ))) / 2‖ ^ 2
      = ((a + e) / 2) ^ 2 + ((c - d) / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- **Step 1.** Where `p ≠ 0`, the integrand defined with `deriv` is `RP b (cos k_x) (cos k_y)`. -/
theorem dens_eq (b x y : ℝ) (hp : p x y ≠ 0) :
    ‖dz (fun x y => q b x y / (p x y : ℂ)) x y‖ ^ 2 = RP b (Real.cos x) (Real.cos y) := by
  have hfx : (fun s => q b s y / (p s y : ℂ))
      = fun s => ((qr b s y / p s y : ℝ) : ℂ) + I * ((qi b s y / p s y : ℝ) : ℂ) :=
    funext fun s => q_div_eq b s y
  have hfy : (fun s => q b x s / (p x s : ℂ))
      = fun s => ((qr b x s / p x s : ℝ) : ℂ) + I * ((qi b x s / p x s : ℝ) : ℂ) :=
    funext fun s => q_div_eq b x s
  have hx : HasDerivAt (fun s => ((qr b s y / p s y : ℝ) : ℂ) + I * ((qi b s y / p s y : ℝ) : ℂ))
      _ x := (((hasDerivAt_qr_x b x y).div (hasDerivAt_p_x x y) hp).ofReal_comp).add
    ((((hasDerivAt_qi_x b x y).div (hasDerivAt_p_x x y) hp).ofReal_comp).const_mul I)
  have hy : HasDerivAt (fun s => ((qr b x s / p x s : ℝ) : ℂ) + I * ((qi b x s / p x s : ℝ) : ℂ))
      _ y := (((hasDerivAt_qr_y b x y).div (hasDerivAt_p_y x y) hp).ofReal_comp).add
    ((((hasDerivAt_qi_y b x y).div (hasDerivAt_p_y x y) hp).ofReal_comp).const_mul I)
  unfold dz
  simp only
  rw [hfx, hfy, hx.deriv, hy.deriv, norm_aux]
  have hP : pP (Real.cos x) (Real.cos y) ≠ 0 := by rwa [← p_eq_pP]
  have h := dens_alg b (Real.sin x) (Real.cos x) (Real.sin y) (Real.cos y)
    (Real.sin_sq_add_cos_sq x) (Real.sin_sq_add_cos_sq y) hP
  simp only at h
  rw [p_eq_pP]
  unfold qr qi
  exact h

/-! ## Step 3: the inner integral -/

/-- `Θ(y) = y + 2 arctan(r sin y/(1 - r cos y))` with `r = (1-σ)/(1+σ)`; `Θ' = 2σ/p`. -/
def Θ (s y : ℝ) : ℝ :=
  y + 2 * Real.arctan ((1 - s) / (1 + s) * Real.sin y / (1 - (1 - s) / (1 + s) * Real.cos y))

theorem theta_alg (r c sn s : ℝ) (hsc : sn ^ 2 + c ^ 2 = 1) (hr : r = (1 - s) / (1 + s))
    (hs0 : 0 < s) (hs1 : s < 1) (hc : c ≤ 1) (hd : 1 - r * c ≠ 0) :
    1 + 2 * (1 / (1 + (r * sn / (1 - r * c)) ^ 2)
      * ((r * c * (1 - r * c) - r * sn * (r * sn)) / (1 - r * c) ^ 2)) = 2 * s / Dp s c := by
  have hq : 1 + (r * sn / (1 - r * c)) ^ 2 = (1 - 2 * r * c + r ^ 2) / (1 - r * c) ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hd)]
    congr 1
    linear_combination r ^ 2 * hsc
  have hn : r * c * (1 - r * c) - r * sn * (r * sn) = r * c - r ^ 2 := by
    linear_combination (-r ^ 2) * hsc
  have hr0 : 0 ≤ r := by rw [hr]; apply div_nonneg <;> linarith
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  have hm : 1 - 2 * r * c + r ^ 2 ≠ 0 := by nlinarith
  have hD : Dp s c ≠ 0 := (Dp_pos s c hs0 hs1 hc).ne'
  rw [hq, hn]
  field_simp
  rw [hr] at *
  unfold Dp at *
  field_simp
  ring

theorem hasDerivAt_Θ (s y : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (Θ s) (2 * s / Dp s (Real.cos y)) y := by
  set r := (1 - s) / (1 + s) with hr
  have hr0 : 0 ≤ r := by rw [hr]; apply div_nonneg <;> linarith
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  have hd : 1 - r * Real.cos y ≠ 0 := by nlinarith [Real.cos_le_one y]
  have hu := ((Real.hasDerivAt_sin y).const_mul r).div
    ((hasDerivAt_const y (1 : ℝ)).sub ((Real.hasDerivAt_cos y).const_mul r)) hd
  have h := (hasDerivAt_id y).add (hu.arctan.const_mul 2)
  refine h.congr_deriv ?_
  rw [← theta_alg r (Real.cos y) (Real.sin y) s (Real.sin_sq_add_cos_sq y) hr hs0 hs1
    (Real.cos_le_one y) hd]
  simp only [Pi.div_apply, Pi.sub_apply]
  ring

theorem hasDerivAt_Tpart (b s y : ℝ) (hD : Dp s (Real.cos y) ≠ 0) :
    HasDerivAt (fun y => Real.sin y * Tp b s (Real.cos y) / Dp s (Real.cos y) ^ 3)
      ((Real.cos y * Tp b s (Real.cos y) - Real.sin y ^ 2 * Tp' b s (Real.cos y))
          / Dp s (Real.cos y) ^ 3
        - 3 * (1 - s ^ 2) * Real.sin y ^ 2 * Tp b s (Real.cos y) / Dp s (Real.cos y) ^ 4) y := by
  have hc := Real.hasDerivAt_cos y
  have hT : HasDerivAt (fun y => Tp b s (Real.cos y))
      (Tp' b s (Real.cos y) * -Real.sin y) y := by
    have := ((hc.const_mul (t1 b s)).const_add (t0 b s)).add ((hc.pow 2).const_mul (t2 b s))
    refine this.congr_deriv ?_
    unfold Tp'
    push_cast
    ring
  have hDd : HasDerivAt (fun y => Dp s (Real.cos y)) ((1 - s ^ 2) * Real.sin y) y := by
    have := (hasDerivAt_const y (1 + s ^ 2)).sub (hc.const_mul (1 - s ^ 2))
    exact this.congr_deriv (by ring)
  have h := ((Real.hasDerivAt_sin y).mul hT).div (hDd.pow 3) (pow_ne_zero 3 hD)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply]
  push_cast
  field_simp
  ring

/-- The antiderivative of the inner integrand. -/
def Ψ (b s y : ℝ) : ℝ :=
  c4 b s * y + Real.sin y * Tp b s (Real.cos y) / Dp s (Real.cos y) ^ 3 + Kc b s / (2 * s) * Θ s y

theorem hasDerivAt_Ψ (b s y : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (Ψ b s) (RP b (1 - 2 * s ^ 2) (Real.cos y)) y := by
  have hD : Dp s (Real.cos y) ≠ 0 := (Dp_pos s _ hs0 hs1 (Real.cos_le_one y)).ne'
  have h1 : 1 - s ^ 2 ≠ 0 := by nlinarith
  have h := (((hasDerivAt_id y).const_mul (c4 b s)).add (hasDerivAt_Tpart b s y hD)).add
    ((hasDerivAt_Θ s y hs0 hs1).const_mul (Kc b s / (2 * s)))
  refine h.congr_deriv ?_
  rw [← inner_alg b s (Real.cos y) h1 hD, Real.sin_sq]
  have hs : s ≠ 0 := hs0.ne'
  field_simp
  ring

theorem continuous_RP_slice (b X : ℝ) (hX : -1 ≤ X) (hX1 : X < 1) :
    Continuous fun y => RP b X (Real.cos y) := by
  have hne : ∀ y, pP X (Real.cos y) ^ 4 ≠ 0 := fun y =>
    pow_ne_zero 4 (pP_pos X _ hX hX1 (Real.cos_le_one y)).ne'
  have hn : Continuous fun y => NrP b X (Real.cos y) ^ 2
      + (1 - X ^ 2) * (1 - Real.cos y ^ 2) * MP b X (Real.cos y) ^ 2 := by
    unfold NrP MP; fun_prop
  have hd : Continuous fun y => pP X (Real.cos y) ^ 4 := by unfold pP; fun_prop
  exact hn.div hd hne

/-- **Step 3.** The inner integral at `cos k_x = 1 - 2σ²`, `0 < σ < 1`. -/
theorem inner_integral (b s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ y in (-Real.pi)..Real.pi, RP b (1 - 2 * s ^ 2) (Real.cos y) = Real.pi * fP b s := by
  have hX : -1 ≤ 1 - 2 * s ^ 2 := by nlinarith
  have hX1 : 1 - 2 * s ^ 2 < 1 := by nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_Ψ b s y hs0 hs1)
    ((continuous_RP_slice b _ hX hX1).intervalIntegrable _ _)]
  have h1 : 1 - s ^ 2 ≠ 0 := by nlinarith
  rw [← inner_value b s h1 (by linarith)]
  simp only [Ψ, Θ, Real.sin_pi, Real.cos_pi, Real.sin_neg, Real.cos_neg, neg_zero, mul_zero,
    zero_div, Real.arctan_zero]
  ring

/-! ## Step 4: the outer integral -/

theorem horner_step {f : ℝ → ℝ} {f' s : ℝ} (c : ℝ) (h : HasDerivAt f f' s) :
    HasDerivAt (fun z => c + z * f z) (f s + s * f') s := by
  have := (hasDerivAt_const s c).add ((hasDerivAt_id s).mul h)
  exact this.congr_deriv (by simp)

theorem hasDerivAt_QP (b s : ℝ) : HasDerivAt (QP b) (QP' b s) s := by
  have := horner_step (-(256*b^2 - 176*b + 69)/480) (horner_step (-(176*b^2 - 176*b + 69)/160)
    (horner_step (-(104*b^2 - 139*b + 51)/120) (horner_step (-(32*b^2 - 29*b + 7)/24)
    (horner_step (-(22*b^2 - 16*b + 3)/16) (horner_step (-(94*b^2 - 64*b + 11)/240)
    (horner_step (3*(2*b - 1)^2/160) (hasDerivAt_const s ((2*b - 1)^2/160))))))))
  refine this.congr_deriv ?_
  unfold QP'
  ring

theorem hasDerivAt_QP_comp (b : ℝ) {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => QP b (g x)) (QP' b (g x) * g') x :=
  (hasDerivAt_QP b (g x)).comp x hg

/-- Antiderivative of `x ↦ fP(sin(x/2))`. -/
def Φo (b x : ℝ) : ℝ :=
  2 * (Real.cos (x / 2) * QP b (Real.sin (x / 2)) / (1 + Real.sin (x / 2)) ^ 3)

theorem hasDerivAt_Φo (b x : ℝ) (hx : 1 + Real.sin (x / 2) ≠ 0) :
    HasDerivAt (Φo b) (fP b (Real.sin (x / 2))) x := by
  have hh : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have hs : HasDerivAt (fun x => Real.sin (x / 2)) (Real.cos (x / 2) * (1 / 2)) x := hh.sin
  have hc : HasDerivAt (fun x => Real.cos (x / 2)) (-Real.sin (x / 2) * (1 / 2)) x := hh.cos
  have hQ : HasDerivAt (fun x => QP b (Real.sin (x / 2)))
      (QP' b (Real.sin (x / 2)) * (Real.cos (x / 2) * (1 / 2))) x :=
    hasDerivAt_QP_comp b hs
  have hd : HasDerivAt (fun x => (1 + Real.sin (x / 2)) ^ 3)
      (3 * (1 + Real.sin (x / 2)) ^ 2 * (Real.cos (x / 2) * (1 / 2))) x := by
    have := (hs.const_add 1).pow 3
    refine this.congr_deriv ?_
    push_cast
    ring
  have h : HasDerivAt (fun x => 2 * (Real.cos (x / 2) * QP b (Real.sin (x / 2))
      / (1 + Real.sin (x / 2)) ^ 3)) _ x := ((hc.mul hQ).div hd (pow_ne_zero 3 hx)).const_mul 2
  refine h.congr_deriv ?_
  rw [← outer_alg b _ hx, ← Real.cos_sq']
  simp only [Pi.mul_apply]
  ring

theorem continuous_fP_abs (b : ℝ) : Continuous fun x => fP b |Real.sin (x / 2)| := by
  have hne : ∀ x, 32 * (1 + |Real.sin (x / 2)|) ^ 3 ≠ 0 := fun x => by positivity
  have hn : Continuous fun x : ℝ =>
      (-|Real.sin (x / 2)| * (|Real.sin (x / 2)| ^ 7 + 3 * |Real.sin (x / 2)| ^ 6
        - 4 * |Real.sin (x / 2)| ^ 5 - 20 * |Real.sin (x / 2)| ^ 4 - 20 * |Real.sin (x / 2)| ^ 3
        - 4 * |Real.sin (x / 2)| ^ 2 + |Real.sin (x / 2)| - 5))
      + (4 * |Real.sin (x / 2)| * (|Real.sin (x / 2)| ^ 7 + 3 * |Real.sin (x / 2)| ^ 6
        - 6 * |Real.sin (x / 2)| ^ 5 - 26 * |Real.sin (x / 2)| ^ 4 - 23 * |Real.sin (x / 2)| ^ 3
        + 3 * |Real.sin (x / 2)| ^ 2 + 10 * |Real.sin (x / 2)| - 2)) * b
      + (-4 * (|Real.sin (x / 2)| ^ 8 + 3 * |Real.sin (x / 2)| ^ 7 - 9 * |Real.sin (x / 2)| ^ 6
        - 35 * |Real.sin (x / 2)| ^ 5 - 28 * |Real.sin (x / 2)| ^ 4 + 12 * |Real.sin (x / 2)| ^ 3
        + 20 * |Real.sin (x / 2)| ^ 2 - 4 * |Real.sin (x / 2)| - 4)) * b ^ 2 := by fun_prop
  have hd : Continuous fun x : ℝ => 32 * (1 + |Real.sin (x / 2)|) ^ 3 := by fun_prop
  exact hn.div hd hne

theorem outer_half (b : ℝ) :
    ∫ x in (0 : ℝ)..Real.pi, fP b (Real.sin (x / 2)) = -2 * QP b 0 := by
  have hpos : ∀ x ∈ uIcc 0 Real.pi, 0 ≤ Real.sin (x / 2) := by
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  have hcont : ContinuousOn (fun x => fP b (Real.sin (x / 2))) (uIcc 0 Real.pi) := by
    refine (continuous_fP_abs b).continuousOn.congr fun x hx => ?_
    simp only [abs_of_nonneg (hpos x hx)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_Φo b x (by linarith [hpos x hx])) hcont.intervalIntegrable]
  simp [Φo]

/-- **Step 4.** The outer integral. -/
theorem outer_integral (b : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, fP b |Real.sin (x / 2)| = -4 * QP b 0 := by
  have hc := continuous_fP_abs b
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ x in (-Real.pi)..0, fP b |Real.sin (x / 2)|
      = ∫ x in (0 : ℝ)..Real.pi, fP b |Real.sin (x / 2)| := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg]
    simp only [neg_zero, neg_div, Real.sin_neg, abs_neg]
  have h2 : ∫ x in (0 : ℝ)..Real.pi, fP b |Real.sin (x / 2)|
      = ∫ x in (0 : ℝ)..Real.pi, fP b (Real.sin (x / 2)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hx
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
      (by linarith [hx.2, Real.pi_pos]))]
  rw [h1, h2, outer_half]
  ring

/-! ## Step 2: Fubini and assembly -/

/-- The integrand as a function on the plane. -/
def RPf (b : ℝ) (k : ℝ × ℝ) : ℝ := RP b (Real.cos k.1) (Real.cos k.2)

theorem measurable_RPf (b : ℝ) : Measurable (RPf b) := by
  have hn : Continuous fun k : ℝ × ℝ => NrP b (Real.cos k.1) (Real.cos k.2) ^ 2
      + (1 - Real.cos k.1 ^ 2) * (1 - Real.cos k.2 ^ 2) * MP b (Real.cos k.1) (Real.cos k.2) ^ 2 := by
    unfold NrP MP; fun_prop
  have hd : Continuous fun k : ℝ × ℝ => pP (Real.cos k.1) (Real.cos k.2) ^ 4 := by
    unfold pP; fun_prop
  have h : RPf b = (fun k : ℝ × ℝ => NrP b (Real.cos k.1) (Real.cos k.2) ^ 2
      + (1 - Real.cos k.1 ^ 2) * (1 - Real.cos k.2 ^ 2) * MP b (Real.cos k.1) (Real.cos k.2) ^ 2)
      / (fun k : ℝ × ℝ => pP (Real.cos k.1) (Real.cos k.2) ^ 4) := by
    funext k; rfl
  rw [h]
  exact hn.measurable.div hd.measurable

theorem RPf_nonneg (b : ℝ) (k : ℝ × ℝ) : 0 ≤ RPf b k :=
  RP_nonneg b _ _ (Real.cos_sq_le_one _) (Real.cos_sq_le_one _)

/-- The line `k_x = 0` is null. -/
theorem ae_fst_ne_zero : ∀ᵐ k : ℝ × ℝ ∂volume, k.1 ≠ 0 := by
  rw [ae_iff]
  have : {a : ℝ × ℝ | ¬a.1 ≠ 0} = {0} ×ˢ univ := by ext k; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- All but three points of the line. -/
theorem ae_good : ∀ᵐ x : ℝ ∂volume, x ≠ 0 ∧ x ≠ Real.pi ∧ x ≠ -Real.pi := by
  rw [ae_iff]
  apply Set.Finite.measure_zero
  apply (Set.toFinite ({0, Real.pi, -Real.pi} : Set ℝ)).subset
  intro a h
  simp only [mem_ofPred_eq, not_and_or, not_not] at h
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

theorem cos_lt_one_of (x : ℝ) (h1 : -Real.pi ≤ x) (h2 : x ≤ Real.pi) (h0 : x ≠ 0) :
    Real.cos x < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one x) fun h => h0 ?_
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])).1 h

theorem p_ne_zero_of (x y : ℝ) (h1 : -Real.pi ≤ x) (h2 : x ≤ Real.pi) (h0 : x ≠ 0) :
    p x y ≠ 0 := by
  rw [p_eq_pP]
  exact (pP_pos _ _ (Real.neg_one_le_cos x) (cos_lt_one_of x h1 h2 h0) (Real.cos_le_one y)).ne'

theorem half_angle (x : ℝ) : Real.cos x = 1 - 2 * |Real.sin (x / 2)| ^ 2 := by
  rw [sq_abs]
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  have := Real.sin_sq_add_cos_sq (x / 2)
  linarith

theorem sigma_bounds (x : ℝ) (h1 : -Real.pi < x) (h2 : x < Real.pi) (h0 : x ≠ 0) :
    0 < |Real.sin (x / 2)| ∧ |Real.sin (x / 2)| < 1 := by
  constructor
  · refine abs_pos.2 fun h => h0 ?_
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).1 h
    linarith
  · have hc : 0 < Real.cos (x / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h := Real.sin_sq_add_cos_sq (x / 2)
    have hs : |Real.sin (x / 2)| ^ 2 < 1 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (Real.sin (x / 2))]

/-- The inner integral as a set integral, at a good `x`. -/
theorem slice_integral (b x : ℝ) (h1 : -Real.pi < x) (h2 : x < Real.pi) (h0 : x ≠ 0) :
    ∫ y in Icc (-Real.pi) Real.pi, RPf b (x, y) = Real.pi * fP b |Real.sin (x / 2)| := by
  obtain ⟨hs0, hs1⟩ := sigma_bounds x h1 h2 h0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simp only [RPf]
  rw [half_angle x]
  exact inner_integral b _ hs0 hs1

theorem measurableSet_square : MeasurableSet square :=
  measurableSet_Icc.prod measurableSet_Icc

/-- The integrand of `J` equals `RPf` almost everywhere on the square. -/
theorem dens_ae (b : ℝ) :
    (fun k : ℝ × ℝ => ‖dz (fun x y => q b x y / (p x y : ℂ)) k.1 k.2‖ ^ 2)
      =ᵐ[volume.restrict square] RPf b := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_square]
  filter_upwards [ae_fst_ne_zero] with k hk hks
  exact dens_eq b k.1 k.2 (p_ne_zero_of k.1 k.2 hks.1.1 hks.1.2 hk)

theorem integrableOn_RPf (b : ℝ) : IntegrableOn (RPf b) square := by
  rw [IntegrableOn, square, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [integrable_prod_iff (measurable_RPf b).aestronglyMeasurable]
  constructor
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_good] with x hx hxI
    exact (continuous_RP_slice b (Real.cos x) (Real.neg_one_le_cos x)
      (cos_lt_one_of x hxI.1 hxI.2 hx.1)).integrableOn_Icc
  · have hg : Continuous fun x => Real.pi * fP b |Real.sin (x / 2)| :=
      continuous_const.mul (continuous_fP_abs b)
    refine (hg.integrableOn_Icc (a := -Real.pi) (b := Real.pi)).congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_good] with x hx hxI
    have hlt1 : -Real.pi < x := lt_of_le_of_ne hxI.1 (Ne.symm hx.2.2)
    have hlt2 : x < Real.pi := lt_of_le_of_ne hxI.2 hx.2.1
    simp only [Real.norm_of_nonneg (RPf_nonneg b _)]
    exact (slice_integral b x hlt1 hlt2 hx.1).symm

/-- `J(b) = π · (-4 QP(0))`. -/
theorem J_formula (b : ℝ) : J b = Real.pi * (-4 * QP b 0) := by
  have h1 : J b = ∫ k in square, RPf b k := integral_congr_ae (dens_ae b)
  have hI := integrableOn_RPf b
  rw [h1]
  rw [square, Measure.volume_eq_prod] at hI ⊢
  rw [setIntegral_prod _ hI]
  have h2 : ∫ x in Icc (-Real.pi) Real.pi, ∫ y in Icc (-Real.pi) Real.pi, RPf b (x, y)
      = ∫ x in Icc (-Real.pi) Real.pi, Real.pi * fP b |Real.sin (x / 2)| := by
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [ae_good] with x hx hxI
    exact slice_integral b x (lt_of_le_of_ne hxI.1 (Ne.symm hx.2.2))
      (lt_of_le_of_ne hxI.2 hx.2.1) hx.1
  rw [h2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_const_mul, outer_integral]

/-! ## Proposition J -/

/-- The integrand of `J` is integrable on the square, so `J` is a genuine Lebesgue integral. -/
theorem J_integrable (b : ℝ) :
    IntegrableOn (fun k : ℝ × ℝ => ‖dz (fun x y => q b x y / (p x y : ℂ)) k.1 k.2‖ ^ 2) square :=
  (integrableOn_RPf b).congr_fun_ae (dens_ae b).symm

/-- **Proposition J.** `J(b)/π = 23/40 - (22/15) b + (32/15) b²`. -/
theorem propJ (b : ℝ) : J b / Real.pi = 23 / 40 - 22 / 15 * b + 32 / 15 * b ^ 2 := by
  rw [J_formula, QP_zero]
  field_simp
  ring

/-- The minimum: `J(11/32) = 31π/96`. -/
theorem propJ_min : J (11 / 32) = 31 * Real.pi / 96 := by
  rw [J_formula, QP_zero]
  ring

/-- `b = 11/32` minimises `J`. -/
theorem propJ_le (b : ℝ) : J (11 / 32) ≤ J b := by
  rw [J_formula, J_formula, QP_zero, QP_zero]
  have := Real.pi_pos
  nlinarith [sq_nonneg (b - 11 / 32)]

end Qgeo.PropJ

#print axioms Qgeo.PropJ.propJ
#print axioms Qgeo.PropJ.propJ_min
#print axioms Qgeo.PropJ.propJ_le
#print axioms Qgeo.PropJ.J_integrable
