import Qgeo.TorusAlg
import Qgeo.Bound

/-!
# Stage 1: Lemma `appK:closed` for `1/2 < A < 1`, computed

The `y` integral by the standard integrals `∫ (α - β cos y)^{-m}` (`Qgeo/TrigInt.lean`), the `x`
integral by evenness, the `c₄` part again by `TrigInt`, and the rest by the substitution
`u = cos(x/2)/√(cos²(x/2) + 2A sin²(x/2))`, which makes it the rational function `PF` on `[0, 1]`.
-/

noncomputable section

set_option maxHeartbeats 1000000

namespace Qgeo

open Real intervalIntegral MeasureTheory

/-! ## The inner integral -/

theorem ab_of {A X : ℝ} (hA1 : 1 / 2 < A) (hA2 : A < 1) (hX : -1 ≤ X) (hX1 : X < 1) :
    |beX A X| < alX A X ∧ 0 < beX A X ∧ 0 < Qx A X := by
  unfold alX beX Qx
  have hb : 0 < A + (1 - A) * X := by nlinarith
  refine ⟨?_, hb, by nlinarith⟩
  rw [abs_of_pos hb]
  nlinarith

/-- `∫_{-π}^{π} G(X, cos y)/p⁴ dy = 2π (P₄/β⁴ + S · NR/(8 β⁴ Q⁴))`, `S = √(α² - β²)`. -/
theorem inner_formula_X {A b X : ℝ} (hA1 : 1 / 2 < A) (hA2 : A < 1) (hX : -1 ≤ X) (hX1 : X < 1) :
    (∫ y in (-π)..π, Gf A b X (cos y) / pXY A X (cos y) ^ 4)
      = 2 * π * (PP4 A b X / beX A X ^ 4
        + √(alX A X ^ 2 - beX A X ^ 2) * NR A b X / (8 * beX A X ^ 4 * Qx A X ^ 4)) := by
  obtain ⟨hab, hβ, hQ⟩ := ab_of hA1 hA2 hX hX1
  have hR := Rodd_eq A b X (ne_of_lt hX1) hβ.ne' hQ.ne'
  have hpXY : ∀ y, pXY A X (cos y) = alX A X - beX A X * cos y := fun y => pXY_eq A X (cos y)
  have hG := fun y => G_expand A b X (cos y)
  generalize alX A X = α at hab hR hpXY hG ⊢
  generalize beX A X = β at hab hβ hR hpXY hG ⊢
  generalize Qx A X = q at hQ hR ⊢
  generalize NR A b X = nr at hR ⊢
  generalize PP0 A b X = p0 at hR hG ⊢
  generalize PP1 A b X = p1 at hR hG ⊢
  generalize PP2 A b X = p2 at hR hG ⊢
  generalize PP3 A b X = p3 at hR hG ⊢
  generalize PP4 A b X = p4 at hG ⊢
  have hS2 : 0 < α ^ 2 - β ^ 2 := S2_pos hab
  have hS0 : 0 < √(α ^ 2 - β ^ 2) := Real.sqrt_pos.mpr hS2
  have hSS : √(α ^ 2 - β ^ 2) ^ 2 = α ^ 2 - β ^ 2 := Real.sq_sqrt hS2.le
  generalize √(α ^ 2 - β ^ 2) = S at hS0 hSS ⊢
  -- pointwise decomposition
  have hpt : ∀ y, Gf A b X (cos y) / pXY A X (cos y) ^ 4 = p4 / β ^ 4
      + p3 / β ^ 4 * (1 / (α - β * cos y) ^ 1) + p2 / β ^ 4 * (1 / (α - β * cos y) ^ 2)
      + p1 / β ^ 4 * (1 / (α - β * cos y) ^ 3) + p0 / β ^ 4 * (1 / (α - β * cos y) ^ 4) := by
    intro y
    have hw := (w_pos hab y).ne'
    rw [hpXY y]
    have hG' : Gf A b X (cos y) = (p0 + p1 * (α - β * cos y) + p2 * (α - β * cos y) ^ 2
        + p3 * (α - β * cos y) ^ 3 + p4 * (α - β * cos y) ^ 4) / β ^ 4 := by
      rw [eq_div_iff (by positivity)]; exact hG y
    rw [hG']
    field_simp
    ring
  have hcont : ∀ m : ℕ, Continuous fun y => 1 / (α - β * cos y) ^ m := fun m =>
    continuous_const.div ((continuous_const.sub (continuous_const.mul continuous_cos)).pow m)
      (fun y => (pow_pos (w_pos hab y) m).ne')
  have hii : ∀ m : ℕ, ∀ c : ℝ, IntervalIntegrable (fun y => c * (1 / (α - β * cos y) ^ m))
      volume (-π) π := fun m c => ((hcont m).const_mul c).intervalIntegrable _ _
  rw [integral_congr (fun y _ => hpt y)]
  rw [integral_add (((intervalIntegrable_const).add (hii 1 _)).add (hii 2 _) |>.add (hii 3 _))
      (hii 4 _),
    integral_add (((intervalIntegrable_const).add (hii 1 _)).add (hii 2 _)) (hii 3 _),
    integral_add ((intervalIntegrable_const).add (hii 1 _)) (hii 2 _),
    integral_add intervalIntegrable_const (hii 1 _)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rw [(intInv hab hS0 hSS 1 le_rfl (by norm_num)).2, (intInv hab hS0 hSS 2 (by norm_num)
    (by norm_num)).2, (intInv hab hS0 hSS 3 (by norm_num) (by norm_num)).2,
    (intInv hab hS0 hSS 4 (by norm_num) (by norm_num)).2]
  have hM1 : Mp 1 α β = 1 := rfl
  rw [hM1]
  generalize Mp 2 α β = m2 at hR ⊢
  generalize Mp 3 α β = m3 at hR ⊢
  generalize Mp 4 α β = m4 at hR ⊢
  have k3 : p3 = (α ^ 2 - β ^ 2) * β ^ 4 * (nr / (8 * β ^ 4 * q ^ 4)) - p2 * m2 - p1 * m3 - p0 * m4 := by
    rw [← hR]; field_simp; ring
  rw [k3, ← hSS]
  field_simp
  ring

/-- The inner integral at `x` with `cos x ≠ 1`. -/
theorem inner_formula {A b x : ℝ} (hA1 : 1 / 2 < A) (hA2 : A < 1) (hx : cos x ≠ 1) :
    (∫ y in (-π)..π, Fr A b (x, y))
      = 2 * π * (PP4 A b (cos x) / beX A (cos x) ^ 4
        + √(alX A (cos x) ^ 2 - beX A (cos x) ^ 2) * NR A b (cos x)
          / (8 * beX A (cos x) ^ 4 * Qx A (cos x) ^ 4)) := by
  have h := inner_formula_X (b := b) hA1 hA2 (neg_one_le_cos x) (lt_of_le_of_ne (cos_le_one x) hx)
  unfold Fr
  exact h

/-! ## The substitution `u = U(x)` -/

/-- `D(x) = cos²(x/2) + 2A sin²(x/2)`. -/
def Dh (A x : ℝ) : ℝ := cos (x / 2) ^ 2 + 2 * A * sin (x / 2) ^ 2

/-- `U(x) = cos(x/2)/√D(x)`. -/
def Uf (A x : ℝ) : ℝ := cos (x / 2) / √(Dh A x)

/-- `U'(x) = -A sin(x/2)/D(x)^{3/2}`. -/
def Ud (A x : ℝ) : ℝ := -(A * sin (x / 2)) / √(Dh A x) ^ 3

theorem Dh_pos {A : ℝ} (hA : 0 < A) (x : ℝ) : 0 < Dh A x := by
  unfold Dh
  have h := sin_sq_add_cos_sq (x / 2)
  rcases le_total A (1 / 2) with h1 | h1
  · nlinarith [sq_nonneg (sin (x / 2)), sq_nonneg (cos (x / 2))]
  · nlinarith [sq_nonneg (sin (x / 2)), sq_nonneg (cos (x / 2))]

theorem Uf_hasDerivAt {A : ℝ} (hA : 0 < A) (x : ℝ) : HasDerivAt (Uf A) (Ud A x) x := by
  have hD := Dh_pos hA x
  have hc : HasDerivAt (fun x => cos (x / 2)) (-sin (x / 2) * (1 / 2)) x :=
    ((hasDerivAt_id' x).div_const 2).cos
  have hs : HasDerivAt (fun x => sin (x / 2)) (cos (x / 2) * (1 / 2)) x :=
    ((hasDerivAt_id' x).div_const 2).sin
  have hDd : HasDerivAt (Dh A) (2 * cos (x / 2) * (-sin (x / 2) * (1 / 2))
      + 2 * A * (2 * sin (x / 2) * (cos (x / 2) * (1 / 2)))) x := by
    have := (hc.pow 2).add ((hs.pow 2).const_mul (2 * A))
    unfold Dh
    convert this using 1
    push_cast; ring
  have hR := hDd.sqrt hD.ne'
  have hq := hc.div hR (Real.sqrt_pos.mpr hD).ne'
  refine hq.congr_deriv ?_
  unfold Ud
  have hR2 : √(Dh A x) ^ 2 = Dh A x := Real.sq_sqrt hD.le
  have hRp : 0 < √(Dh A x) := Real.sqrt_pos.mpr hD
  have hcs := sin_sq_add_cos_sq (x / 2)
  unfold Dh at hR2 hRp ⊢
  generalize √(cos (x / 2) ^ 2 + 2 * A * sin (x / 2) ^ 2) = R at hR2 hRp ⊢
  field_simp
  linear_combination (-sin (x / 2)) * hR2 + (-2 * A * sin (x / 2)) * hcs

theorem Ud_cont {A : ℝ} (hA : 0 < A) : Continuous (Ud A) := by
  unfold Ud
  have hc : Continuous (Dh A) := by unfold Dh; fun_prop
  refine Continuous.div (by fun_prop : Continuous fun x : ℝ => -(A * sin (x / 2)))
    ((hc.sqrt).pow 3) (fun x => ?_)
  exact (pow_pos (Real.sqrt_pos.mpr (Dh_pos hA x)) 3).ne'

theorem Uf_zero (A : ℝ) : Uf A 0 = 1 := by
  simp [Uf, Dh]

theorem Uf_pi (A : ℝ) : Uf A π = 0 := by
  simp [Uf]

/-- The partial-fraction form of the `u` integrand. -/
def PF (t b u : ℝ) : ℝ :=
  pa0 t b + pa1 t b * u ^ 2 + pa2 t b * u ^ 4 + bk1 t b / (t + u ^ 2)
    + bk2 t b / (t + u ^ 2) ^ 2 + bk3 t b / (t + u ^ 2) ^ 3 + bk4 t b / (t + u ^ 2) ^ 4
    + cc t b / (1 + t * u ^ 2)

theorem PF_cont {t : ℝ} (ht : 0 < t) (b : ℝ) : Continuous (PF t b) := by
  have h1 : ∀ u : ℝ, t + u ^ 2 ≠ 0 := fun u => by positivity
  have h2 : ∀ u : ℝ, 1 + t * u ^ 2 ≠ 0 := fun u => by positivity
  have c1 : Continuous fun u : ℝ => t + u ^ 2 := by fun_prop
  have c2 : Continuous fun u : ℝ => 1 + t * u ^ 2 := by fun_prop
  have q : ∀ (k : ℕ) (r : ℝ), Continuous fun u : ℝ => r / (t + u ^ 2) ^ k := fun k r =>
    continuous_const.div (c1.pow k) (fun u => pow_ne_zero _ (h1 u))
  have p0 : Continuous fun u : ℝ => pa0 t b + pa1 t b * u ^ 2 + pa2 t b * u ^ 4 := by fun_prop
  have e : PF t b = fun u => (pa0 t b + pa1 t b * u ^ 2 + pa2 t b * u ^ 4)
      + bk1 t b / (t + u ^ 2) ^ 1 + bk2 t b / (t + u ^ 2) ^ 2 + bk3 t b / (t + u ^ 2) ^ 3
      + bk4 t b / (t + u ^ 2) ^ 4 + cc t b / (1 + t * u ^ 2) := by
    funext u; unfold PF; ring
  rw [e]
  exact ((((p0.add (q 1 _)).add (q 2 _)).add (q 3 _)).add (q 4 _)).add
    (continuous_const.div c2 h2)

/-- **Pointwise substitution identity** on `(0, π)`:
`S · NR/(8β⁴Q⁴)` at `X = cos x` equals `PF(U x) U'(x)`. -/
theorem subst_pointwise {A b x : ℝ} (hA1 : 1 / 2 < A) (hs : 0 < sin (x / 2)) :
    √(alX A (cos x) ^ 2 - beX A (cos x) ^ 2) * NR A b (cos x)
      / (8 * beX A (cos x) ^ 4 * Qx A (cos x) ^ 4)
      = PF (2 * A - 1) b (Uf A x) * Ud A x := by
  have hA : 0 < A := by linarith
  have ht : 0 < 2 * A - 1 := by linarith
  have hD := Dh_pos hA x
  have hR2 : √(Dh A x) ^ 2 = Dh A x := Real.sq_sqrt hD.le
  have hRp : 0 < √(Dh A x) := Real.sqrt_pos.mpr hD
  have hcs := sin_sq_add_cos_sq (x / 2)
  have hX : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    have := cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    nlinarith
  -- `S = 2 s R`
  have hS : √(alX A (cos x) ^ 2 - beX A (cos x) ^ 2) = 2 * sin (x / 2) * √(Dh A x) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * sin (x / 2) * √(Dh A x))]
    congr 1
    rw [mul_pow, hR2, S2_eq, hX]; unfold Qx Dh; nlinarith
  have hQ : Qx A (cos x) = 2 * √(Dh A x) ^ 2 := by
    rw [hR2, hX]; unfold Qx Dh; nlinarith
  have hβ : beX A (cos x) = 1 + (2 * A - 2) * sin (x / 2) ^ 2 := by
    rw [hX]; unfold beX; ring
  -- `u = U x = c/R`
  have hu1 : 1 + (2 * A - 1) * Uf A x ^ 2 = 2 * A / √(Dh A x) ^ 2 := by
    unfold Uf; rw [div_pow, hR2]; unfold Dh at hR2 ⊢; field_simp; nlinarith
  have hu2 : (2 * A - 1) + Uf A x ^ 2 = 2 * A * (1 + (2 * A - 2) * sin (x / 2) ^ 2)
      / √(Dh A x) ^ 2 := by
    unfold Uf; rw [div_pow, hR2]; unfold Dh at hR2 ⊢; field_simp; nlinarith
  have hXof : Xof (2 * A - 1) (Uf A x) = cos x := by
    unfold Xof
    rw [hu1, hX]
    unfold Uf; rw [div_pow, hR2]; unfold Dh at hR2 ⊢
    field_simp; nlinarith
  have hpf : PF (2 * A - 1) b (Uf A x)
      = -(1 + (2 * A - 1)) * NU (2 * A - 1) b (Uf A x)
        / (32 * (1 + (2 * A - 1)) ^ 4 * ((2 * A - 1) + Uf A x ^ 2) ^ 4
          * (1 + (2 * A - 1) * Uf A x ^ 2)) := by
    unfold PF; rw [gU_pf _ _ _ ht]
  have hnu : NU (2 * A - 1) b (Uf A x)
      = NR A b (cos x) * (1 + (2 * A - 1) * Uf A x ^ 2) ^ 7 := by
    rw [← NU_eq _ _ _ (by positivity), hXof]
    congr 2; ring
  rw [hpf, hnu, hu1, hu2, hS, hQ, hβ]
  unfold Ud
  generalize NR A b (cos x) = nr
  generalize √(Dh A x) = R at hRp hR2
  generalize sin (x / 2) = s at hs
  have hβ' : 0 < 1 + (2 * A - 2) * s ^ 2 ∨ 1 + (2 * A - 2) * s ^ 2 ≤ 0 := lt_or_ge _ _
  rcases hβ' with hb | hb
  · field_simp
    ring
  · have : 1 + (2 * A - 2) * s ^ 2 = 0 ∨ 1 + (2 * A - 2) * s ^ 2 < 0 := eq_or_lt_of_le hb
    rcases this with h0 | h0
    · rw [h0]; simp
    · field_simp
      ring

/-! ## The `u` integral -/

/-- An antiderivative of `PF (h²) b` on `ℝ`, `h > 0`. -/
def FU (h b u : ℝ) : ℝ :=
  pa0 (h ^ 2) b * u + pa1 (h ^ 2) b * u ^ 3 / 3 + pa2 (h ^ 2) b * u ^ 5 / 5
    + u * (r1 (h ^ 2) b / (h ^ 2 + u ^ 2) + r2 (h ^ 2) b / (h ^ 2 + u ^ 2) ^ 2
      + r3 (h ^ 2) b / (h ^ 2 + u ^ 2) ^ 3)
    - cc (h ^ 2) b * arctan (u / h) / h + cc (h ^ 2) b * arctan (h * u) / h

/-- The reduction identity for the `(h² + u²)^{-k}` part. -/
theorem red_identity (h b u : ℝ) (hh : 0 < h) :
    (r1 (h ^ 2) b / (h ^ 2 + u ^ 2) + r2 (h ^ 2) b / (h ^ 2 + u ^ 2) ^ 2
      + r3 (h ^ 2) b / (h ^ 2 + u ^ 2) ^ 3)
    + u * (-(r1 (h ^ 2) b * (2 * u)) / (h ^ 2 + u ^ 2) ^ 2
      - r2 (h ^ 2) b * (2 * (h ^ 2 + u ^ 2) * (2 * u)) / ((h ^ 2 + u ^ 2) ^ 2) ^ 2
      - r3 (h ^ 2) b * (3 * (h ^ 2 + u ^ 2) ^ 2 * (2 * u)) / ((h ^ 2 + u ^ 2) ^ 3) ^ 2)
    - cc (h ^ 2) b / (h ^ 2 + u ^ 2)
    = bk1 (h ^ 2) b / (h ^ 2 + u ^ 2) + bk2 (h ^ 2) b / (h ^ 2 + u ^ 2) ^ 2
      + bk3 (h ^ 2) b / (h ^ 2 + u ^ 2) ^ 3 + bk4 (h ^ 2) b / (h ^ 2 + u ^ 2) ^ 4 := by
  have h1 : 0 < h ^ 2 + u ^ 2 := by positivity
  have h2 : (0 : ℝ) < h ^ 2 + 1 := by positivity
  unfold r1 r2 r3 cc bk1 bk2 bk3 bk4
  field_simp
  ring

theorem FU_hasDerivAt {h : ℝ} (hh : 0 < h) (b u : ℝ) :
    HasDerivAt (FU h b) (PF (h ^ 2) b u) u := by
  have h1 : 0 < h ^ 2 + u ^ 2 := by positivity
  have h2 : 0 < 1 + h ^ 2 * u ^ 2 := by positivity
  have hh' := hh.ne'
  set c1 := r1 (h ^ 2) b
  set c2 := r2 (h ^ 2) b
  set c3 := r3 (h ^ 2) b
  set k := cc (h ^ 2) b
  have dpoly : HasDerivAt (fun u => pa0 (h ^ 2) b * u + pa1 (h ^ 2) b * u ^ 3 / 3
      + pa2 (h ^ 2) b * u ^ 5 / 5) (pa0 (h ^ 2) b + pa1 (h ^ 2) b * u ^ 2 + pa2 (h ^ 2) b * u ^ 4) u := by
    have := (((hasDerivAt_id' u).const_mul (pa0 (h ^ 2) b)).add
      (((hasDerivAt_pow 3 u).const_mul (pa1 (h ^ 2) b)).div_const 3)).add
      (((hasDerivAt_pow 5 u).const_mul (pa2 (h ^ 2) b)).div_const 5)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl, show (5 : ℕ) - 1 = 4 from rfl]
    ring
  have hb1 : HasDerivAt (fun u => h ^ 2 + u ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (h ^ 2)
  have dR : HasDerivAt (fun u => u * (c1 / (h ^ 2 + u ^ 2) + c2 / (h ^ 2 + u ^ 2) ^ 2
      + c3 / (h ^ 2 + u ^ 2) ^ 3))
      ((c1 / (h ^ 2 + u ^ 2) + c2 / (h ^ 2 + u ^ 2) ^ 2 + c3 / (h ^ 2 + u ^ 2) ^ 3)
        + u * (-(c1 * (2 * u)) / (h ^ 2 + u ^ 2) ^ 2
          - c2 * (2 * (h ^ 2 + u ^ 2) * (2 * u)) / ((h ^ 2 + u ^ 2) ^ 2) ^ 2
          - c3 * (3 * (h ^ 2 + u ^ 2) ^ 2 * (2 * u)) / ((h ^ 2 + u ^ 2) ^ 3) ^ 2)) u := by
    have e1 := (hasDerivAt_const u c1).div hb1 h1.ne'
    have e2 := (hasDerivAt_const u c2).div (hb1.pow 2) (by simp only [Pi.pow_apply]; positivity)
    have e3 := (hasDerivAt_const u c3).div (hb1.pow 3) (by simp only [Pi.pow_apply]; positivity)
    have := (hasDerivAt_id' u).mul ((e1.add e2).add e3)
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.div_apply, Pi.add_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp
    ring
  have da1 : HasDerivAt (fun u => k * arctan (u / h) / h) (k / (h ^ 2 + u ^ 2)) u := by
    have := ((((hasDerivAt_id' u).div_const h).arctan).const_mul k).div_const h
    refine this.congr_deriv ?_
    field_simp
  have da2 : HasDerivAt (fun u => k * arctan (h * u) / h) (k / (1 + h ^ 2 * u ^ 2)) u := by
    have := ((((hasDerivAt_id' u).const_mul h).arctan).const_mul k).div_const h
    refine this.congr_deriv ?_
    field_simp
  have hF := ((dpoly.add dR).sub da1).add da2
  unfold FU
  refine hF.congr_deriv ?_
  have hr := red_identity h b u hh
  unfold PF
  linear_combination hr

theorem integral_PF {h : ℝ} (hh : 0 < h) (b : ℝ) :
    (∫ u in (0 : ℝ)..1, PF (h ^ 2) b u) = FU h b 1 - FU h b 0 :=
  integral_eq_sub_of_hasDerivAt (fun u _ => FU_hasDerivAt hh b u)
    ((PF_cont (by positivity) b).intervalIntegrable _ _)

/-! ## The `c₄` part -/

theorem PP4_eq (A b X : ℝ) (hA : A ≠ 1) :
    PP4 A b X = ee0 A b + ee1 A b * beX A X + ee2 A b * beX A X ^ 2 := by
  have h : A - 1 ≠ 0 := sub_ne_zero.mpr hA
  unfold PP4 ee0 ee1 ee2 beX
  field_simp
  ring

theorem c4_integral {A : ℝ} (hA1 : 1 / 2 < A) (hA2 : A < 1) (b : ℝ) :
    (∫ x in (0 : ℝ)..π, PP4 A b (cos x) / beX A (cos x) ^ 4)
      = π * (ee0 A b * Mp 4 A (A - 1) + ee1 A b * Mp 3 A (A - 1) + ee2 A b * Mp 2 A (A - 1))
        / √(2 * A - 1) := by
  have hab : |A - 1| < A := by rw [abs_of_neg (by linarith)]; linarith
  have hS0 : 0 < √(2 * A - 1) := Real.sqrt_pos.mpr (by linarith)
  have hSS : √(2 * A - 1) ^ 2 = A ^ 2 - (A - 1) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]; ring
  have hβ : ∀ x, beX A (cos x) = A - (A - 1) * cos x := fun x => by unfold beX; ring
  have hpos : ∀ x, 0 < A - (A - 1) * cos x := fun x => w_pos hab x
  have hpt : ∀ x, PP4 A b (cos x) / beX A (cos x) ^ 4
      = ee0 A b * (1 / (A - (A - 1) * cos x) ^ 4) + ee1 A b * (1 / (A - (A - 1) * cos x) ^ 3)
        + ee2 A b * (1 / (A - (A - 1) * cos x) ^ 2) := by
    intro x
    rw [PP4_eq A b (cos x) (by linarith), hβ]
    have := (hpos x).ne'
    field_simp
  have hcont : ∀ m : ℕ, Continuous fun x => 1 / (A - (A - 1) * cos x) ^ m := fun m =>
    continuous_const.div ((continuous_const.sub (continuous_const.mul continuous_cos)).pow m)
      (fun x => (pow_pos (hpos x) m).ne')
  have hii : ∀ m : ℕ, ∀ c : ℝ, IntervalIntegrable (fun x => c * (1 / (A - (A - 1) * cos x) ^ m))
      volume 0 π := fun m c => ((hcont m).const_mul c).intervalIntegrable _ _
  rw [integral_congr (fun x _ => hpt x), integral_add ((hii 4 _).add (hii 3 _)) (hii 2 _),
    integral_add (hii 4 _) (hii 3 _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [(intInv hab hS0 hSS 4 (by norm_num) (by norm_num)).1,
    (intInv hab hS0 hSS 3 (by norm_num) (by norm_num)).1,
    (intInv hab hS0 hSS 2 (by norm_num) (by norm_num)).1]
  field_simp

/-! ## The final identity (π and `L` as free symbols `P`, `ℓ`) -/

/-- The coefficient of `π` cancels. -/
theorem pi_cancel {A : ℝ} (b : ℝ) (hA1 : 1 / 2 < A) (hA2 : A < 1) :
    ee0 A b * Mp 4 A (A - 1) + ee1 A b * Mp 3 A (A - 1) + ee2 A b * Mp 2 A (A - 1)
      + cc (2 * A - 1) b / 2 = 0 := by
  have h1 : A - 1 ≠ 0 := by intro e; linarith
  have h2 : 2 * A - 1 ≠ 0 := by intro e; linarith
  have h3 : A ^ 2 - (A - 1) ^ 2 ≠ 0 := by
    have : A ^ 2 - (A - 1) ^ 2 = 2 * A - 1 := by ring
    rw [this]; exact h2
  simp only [Mp]
  unfold ee0 ee1 ee2 cc
  field_simp
  ring

/-- The rest equals the closed form. -/
theorem rest_eq {A : ℝ} (b ℓ : ℝ) (hA1 : 1 / 2 < A) (hA2 : A < 1) :
    -4 * (pa0 (2 * A - 1) b + pa1 (2 * A - 1) b / 3 + pa2 (2 * A - 1) b / 5
      + (r1 (2 * A - 1) b / (2 * A - 1 + 1) + r2 (2 * A - 1) b / (2 * A - 1 + 1) ^ 2
        + r3 (2 * A - 1) b / (2 * A - 1 + 1) ^ 3) + 2 * cc (2 * A - 1) b * ℓ)
      = J0 A ℓ + J1 A ℓ * b + J2 A ℓ * b ^ 2 := by
  have h0 : A ≠ 0 := by intro e; linarith
  have h2 : 2 * A - 1 ≠ 0 := by intro e; linarith
  have h4 : 2 * A - 1 + 1 ≠ 0 := by intro e; linarith
  unfold pa0 pa1 pa2 r1 r2 r3 cc J0 J1 J2
  field_simp
  ring

theorem final_identity {A : ℝ} (b h P ℓ : ℝ) (hA1 : 1 / 2 < A) (hA2 : A < 1) (hh : h ≠ 0) :
    4 * (P * (ee0 A b * Mp 4 A (A - 1) + ee1 A b * Mp 3 A (A - 1) + ee2 A b * Mp 2 A (A - 1)) / h
      - (pa0 (2 * A - 1) b + pa1 (2 * A - 1) b / 3 + pa2 (2 * A - 1) b / 5
        + (r1 (2 * A - 1) b / (2 * A - 1 + 1) + r2 (2 * A - 1) b / (2 * A - 1 + 1) ^ 2
          + r3 (2 * A - 1) b / (2 * A - 1 + 1) ^ 3)
        - cc (2 * A - 1) b * (P / 2 - h * ℓ) / h + cc (2 * A - 1) b * (h * ℓ) / h))
    = J0 A ℓ + J1 A ℓ * b + J2 A ℓ * b ^ 2 := by
  have i1 := pi_cancel b hA1 hA2
  have i2 := rest_eq b ℓ hA1 hA2
  have c1 : cc (2 * A - 1) b * (h * ℓ) / h = cc (2 * A - 1) b * ℓ := by field_simp
  have c2 : cc (2 * A - 1) b * (P / 2 - h * ℓ) / h
      = cc (2 * A - 1) b * P / 2 * h⁻¹ - cc (2 * A - 1) b * ℓ := by field_simp
  rw [c1, c2, ← i2]
  have e : P * (ee0 A b * Mp 4 A (A - 1) + ee1 A b * Mp 3 A (A - 1) + ee2 A b * Mp 2 A (A - 1)) / h
      = P * h⁻¹ * (-(cc (2 * A - 1) b / 2)) := by
    rw [div_eq_mul_inv, mul_comm P, mul_assoc]
    rw [show ee0 A b * Mp 4 A (A - 1) + ee1 A b * Mp 3 A (A - 1) + ee2 A b * Mp 2 A (A - 1)
      = -(cc (2 * A - 1) b / 2) by linarith]
    ring
  rw [e]
  ring

/-! ## Assembly -/

theorem fubini_square {A : ℝ} (hA : 0 < A) (b : ℝ) :
    (∫ k in square, Fr A b k) = ∫ x in (-π)..π, ∫ y in (-π)..π, Fr A b (x, y) := by
  have hint := Fr_integrableOn hA b
  have hle : -π ≤ π := by linarith [pi_pos]
  unfold square at hint ⊢
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]

theorem Fr_even (A b x y : ℝ) : Fr A b (-x, y) = Fr A b (x, y) := by
  simp [Fr, cos_neg]

theorem ae_ne_zero : ∀ᵐ x : ℝ, x ≠ 0 := by
  rw [ae_iff]; simp

/-- **Stage 1.** `J(A, b) = π (j₀ + j₁ b + j₂ b²)` for `1/2 < A < 1`. -/
theorem Jint_stage1 {A : ℝ} (hA1 : 1 / 2 < A) (hA2 : A < 1) (b : ℝ) :
    Jint A b = π * (j0 A + j1 A * b + j2 A * b ^ 2) := by
  have hA : 0 < A := by linarith
  have ht : 0 < 2 * A - 1 := by linarith
  have hh : 0 < √(2 * A - 1) := Real.sqrt_pos.mpr ht
  have hh2 : √(2 * A - 1) ^ 2 = 2 * A - 1 := Real.sq_sqrt ht.le
  have hpi : -π ≤ π := by linarith [pi_pos]
  rw [Jint_eq_Fr hA, fubini_square hA]
  have hβpos : ∀ x, 0 < beX A (cos x) := fun x => by
    unfold beX; nlinarith [neg_one_le_cos x, cos_le_one x]
  set k : ℝ → ℝ := fun x => 2 * π * (PP4 A b (cos x) / beX A (cos x) ^ 4
    + PF (2 * A - 1) b (Uf A x) * Ud A x) with hkdef
  have hPP4c : Continuous fun x => PP4 A b (cos x) / beX A (cos x) ^ 4 := by
    have hP : Continuous fun X => PP4 A b X := by unfold PP4; fun_prop
    have hB : Continuous fun x => beX A (cos x) ^ 4 := by unfold beX; fun_prop
    exact (hP.comp continuous_cos).div hB (fun x => (pow_pos (hβpos x) 4).ne')
  have hUc : Continuous (Uf A) :=
    continuous_iff_continuousAt.mpr fun x => (Uf_hasDerivAt hA x).continuousAt
  have hPU : Continuous fun x => PF (2 * A - 1) b (Uf A x) * Ud A x :=
    ((PF_cont ht b).comp hUc).mul (Ud_cont hA)
  have hkc : Continuous k := continuous_const.mul (hPP4c.add hPU)
  -- the inner integral agrees with `k` on `(0, π]`
  have hin : ∀ x, 0 < x → x ≤ π → (∫ y in (-π)..π, Fr A b (x, y)) = k x := by
    intro x hx0 hxπ
    have hc : cos x ≠ 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hxπ hx0
      rw [cos_zero] at this; exact this.ne
    have hs : 0 < sin (x / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    rw [inner_formula hA1 hA2 hc, subst_pointwise hA1 hs]
  have hae : ∀ᵐ x : ℝ, x ∈ Set.uIoc (-π) π → (∫ y in (-π)..π, Fr A b (x, y)) = k |x| := by
    filter_upwards [ae_ne_zero] with x hx0 hx
    rw [Set.uIoc_of_le hpi] at hx
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · rw [abs_of_neg hneg, ← hin (-x) (by linarith) (by linarith [hx.1])]
      simp only [Fr_even]
    · rw [abs_of_pos hpos]; exact hin x hpos hx.2
  rw [intervalIntegral.integral_congr_ae hae]
  have hkabs : Continuous fun x => k |x| := hkc.comp continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hkabs.intervalIntegrable _ _)
    (hkabs.intervalIntegrable _ _)]
  have e1 : (∫ x in (-π)..0, k |x|) = ∫ x in (0 : ℝ)..π, k x := by
    have : (∫ x in (-π)..0, k |x|) = ∫ x in (-π)..0, k (-x) := by
      refine integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
      simp only [abs_of_nonpos hx.2]
    rw [this, intervalIntegral.integral_comp_neg]
    simp
  have e2 : (∫ x in (0 : ℝ)..π, k |x|) = ∫ x in (0 : ℝ)..π, k x := by
    refine integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le pi_pos.le] at hx
    simp only [abs_of_nonneg hx.1]
  rw [e1, e2]
  have hsplit : (∫ x in (0 : ℝ)..π, k x) = 2 * π * ((∫ x in (0 : ℝ)..π,
      PP4 A b (cos x) / beX A (cos x) ^ 4)
      + ∫ x in (0 : ℝ)..π, (PF (2 * A - 1) b ∘ Uf A) x * Ud A x) := by
    rw [hkdef, intervalIntegral.integral_const_mul,
      integral_add (hPP4c.intervalIntegrable _ _) (hPU.intervalIntegrable _ _)]
    rfl
  rw [hsplit, c4_integral hA1 hA2 b,
    intervalIntegral.integral_comp_mul_deriv (fun x _ => Uf_hasDerivAt hA x)
      (Ud_cont hA).continuousOn (PF_cont ht b), Uf_zero, Uf_pi, intervalIntegral.integral_symm,
    show PF (2 * A - 1) b = PF (√(2 * A - 1) ^ 2) b by rw [hh2], integral_PF hh b]
  have hFU0 : FU (√(2 * A - 1)) b 0 = 0 := by simp [FU]
  have e3 : arctan (1 / √(2 * A - 1)) = π / 2 - √(2 * A - 1) * L (2 * A - 1) := by
    rw [one_div, arctan_inv_of_pos hh, ← atan_bridge hh.le, hh2]
  have e4 : arctan (√(2 * A - 1) * 1) = √(2 * A - 1) * L (2 * A - 1) := by
    rw [mul_one, ← atan_bridge hh.le, hh2]
  have hFU1 : FU (√(2 * A - 1)) b 1 = pa0 (2 * A - 1) b + pa1 (2 * A - 1) b / 3
      + pa2 (2 * A - 1) b / 5
      + (r1 (2 * A - 1) b / (2 * A - 1 + 1) + r2 (2 * A - 1) b / (2 * A - 1 + 1) ^ 2
        + r3 (2 * A - 1) b / (2 * A - 1 + 1) ^ 3)
      - cc (2 * A - 1) b * (π / 2 - √(2 * A - 1) * L (2 * A - 1)) / √(2 * A - 1)
      + cc (2 * A - 1) b * (√(2 * A - 1) * L (2 * A - 1)) / √(2 * A - 1) := by
    unfold FU
    rw [e3, e4, hh2]
    ring
  rw [hFU0, hFU1]
  have hfin := final_identity b (√(2 * A - 1)) π (L (2 * A - 1)) hA1 hA2 hh.ne'
  rw [j0_eq, j1_eq, j2_eq]
  linear_combination π * hfin

end Qgeo
