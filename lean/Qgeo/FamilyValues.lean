import Qgeo.FamilyGap
import Qgeo.RangeDFamily

/-!
# The gap ratio of the two upper bound families is continuous and takes every small value

Paper: `qgeo/paper/main.tex`, Theorem `thm:family` (line 169: "`r_h(ρ)` ... is continuous in `ρ`
and takes every small value"; proof line 615, last sentence of Step 1), and Theorem `thm:rangeD`
(line 177; proof lines 636 to 649), where `κ⁺_d` (line 133, an infimum over `h` of range `d` with
`r_h = r`) needs every small value of `r` to be realised by a member of the family.

* Range one (`Qgeo.FamilyGap`): `hmax` and `hmin` are continuous on all of `ℝ` (a supremum,
  resp. infimum, over the compact square `[0, 2π]²` of a jointly continuous function), `hmax ≥ 1`
  everywhere, so `r` is continuous on all of `ℝ` (`continuous_r`), `r 0 = 0`, `r → 0` as `ρ → 0⁺`.
  Every `x ∈ (0, 7/16]` equals `r ρ` for some `ρ ∈ (0, √2]` (`r_every_small_value`, explicit
  `r₀ = 7/16 ≤ r(√2)`), and that member has `min |h_ρ| = ρ²/2 > 0` and Fourier support in
  `[-1, 1]²`.
* Range `d` (`Qgeo.RangeDFamily`): `Hmax d`, `Hmin d` continuous on `ℝ`, `rD d` continuous on
  `(0, ∞)`, `rD d → 0` as `ρ → 0⁺`; there are `ρ₀ > 0`, `r₀ > 0` with every `x ∈ (0, r₀]` equal
  to `rD d ρ` for some `ρ ∈ (0, ρ₀]`, the member nowhere vanishing (`min |H| = (1 + ε)ρ²/2 > 0`)
  with Fourier support in `[-d, d]²` (`rangeD_every_small_value`). `r₀ = rD d ρ₀`.
* Non-vacuity: `r ρ = 1/8` for some `ρ ∈ (0, √2]`; for `d = 2`, `rD 2 ρ = 1/100` for some
  `ρ ∈ (0, 1/4]` (explicit `ρ₀ = 1/4` and `r₀ = 11/1024 ≤ rD 2 (1/4)`).
* Where the range one family leaves the class: at `ρ = 2`, `h_2(π, 0) = 0` (`h_two_pi_zero`), so
  `r 2 = 0`: at `ρ = 2` the member leaves the nowhere vanishing class.

What stays on paper: `|deg n| = 1` for the members (Step 2 of the proofs), and `T/r`.
-/

namespace Qgeo.FamilyValues

open Real Set Filter Topology Qgeo.FamilyGap Qgeo.RangeDFamily Qgeo.ChebFactor

/-- The fundamental square of the torus. -/
noncomputable def Tsq : Set (ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)

theorem isCompact_Tsq : IsCompact Tsq := isCompact_Icc.prod isCompact_Icc

/-- A function `2π`-periodic in each variable has the same range as its restriction to `Tsq`. -/
theorem range_eq_image_T {f : ℝ × ℝ → ℝ} (h1 : ∀ x y, f (x + 2 * π, y) = f (x, y))
    (h2 : ∀ x y, f (x, y + 2 * π) = f (x, y)) : range f = f '' Tsq := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hpx : Function.Periodic (fun t => f (t, y)) (2 * π) := fun t => h1 t y
  obtain ⟨x', hx', hxe⟩ := hpx.exists_mem_Ico₀ two_pi_pos x
  have hpy : Function.Periodic (fun t => f (x', t)) (2 * π) := fun t => h2 x' t
  obtain ⟨y', hy', hye⟩ := hpy.exists_mem_Ico₀ two_pi_pos y
  exact ⟨(x', y'), ⟨Ico_subset_Icc_self hx', Ico_subset_Icc_self hy'⟩, (hxe.trans hye).symm⟩

/-- An abstract intermediate value step: a function continuous on `(0, a]` and tending to `0` at
`0⁺` takes every value in `(0, f a]` on `(0, a]`. -/
theorem attain_small {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hc : ContinuousOn f (Ioc 0 a))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x) (hxa : x ≤ f a) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ a ∧ f ρ = x := by
  have hI : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 a := Ioo_mem_nhdsGT ha
  obtain ⟨ε, hεx, hε⟩ := ((h0.eventually (gt_mem_nhds hx)).and hI).exists
  have hsub : Icc ε a ⊆ Ioc 0 a := fun t ht => ⟨hε.1.trans_le ht.1, ht.2⟩
  obtain ⟨ρ, hρ, hfρ⟩ := intermediate_value_Icc hε.2.le (hc.mono hsub) ⟨hεx.le, hxa⟩
  exact ⟨ρ, (hsub hρ).1, hρ.2, hfρ⟩

/-! ## Range one -/

/-- `(ρ, k) ↦ |h_ρ(k)|` is jointly continuous. -/
theorem hnorm_joint : Continuous ↿FamilyGap.hnorm := by
  have e : (fun p : ℝ × (ℝ × ℝ) => FamilyGap.hnorm p.1 p.2) = fun p : ℝ × (ℝ × ℝ) =>
      √((p.1 * (sin p.2.1 * (1 - b + b * cos p.2.2))) ^ 2 +
        (p.1 * (sin p.2.2 * (1 - b + b * cos p.2.1))) ^ 2 +
        (3 / 2 - (cos p.2.1 + cos p.2.2) / 2 - (cos p.2.1 * cos p.2.2) / 2 - p.1 ^ 2 / 2) ^ 2) :=
    funext fun p => hnorm_eq p.1 p.2
  show Continuous (fun p : ℝ × (ℝ × ℝ) => FamilyGap.hnorm p.1 p.2)
  rw [e]
  fun_prop

theorem range_hnorm (ρ : ℝ) : range (FamilyGap.hnorm ρ) = FamilyGap.hnorm ρ '' Tsq :=
  range_eq_image_T (fun x y => by show ‖h ρ (x + 2 * π) y‖ = ‖h ρ x y‖; rw [h_add_left])
    (fun x y => by show ‖h ρ x (y + 2 * π)‖ = ‖h ρ x y‖; rw [h_add_right])

/-- `max |h_ρ|` is continuous in `ρ ∈ ℝ`. -/
theorem continuous_hmax : Continuous FamilyGap.hmax := by
  have e : FamilyGap.hmax = fun ρ => sSup (FamilyGap.hnorm ρ '' Tsq) :=
    funext fun ρ => by unfold FamilyGap.hmax; rw [range_hnorm]
  rw [e]
  exact isCompact_Tsq.continuous_sSup hnorm_joint

/-- `min |h_ρ|` is continuous in `ρ ∈ ℝ`. -/
theorem continuous_hmin : Continuous FamilyGap.hmin := by
  have e : FamilyGap.hmin = fun ρ => sInf (FamilyGap.hnorm ρ '' Tsq) :=
    funext fun ρ => by unfold FamilyGap.hmin; rw [range_hnorm]
  rw [e]
  exact isCompact_Tsq.continuous_sInf hnorm_joint

/-- `max |h_ρ| ≥ max(ρ²/2, |2 - ρ²/2|) ≥ 1` for every `ρ`. -/
theorem hmax_ge_one (ρ : ℝ) : 1 ≤ FamilyGap.hmax ρ := by
  have hG := hmax_isGreatest ρ
  have h0 : ‖h ρ 0 0‖ ≤ FamilyGap.hmax ρ := hG.2 ⟨(0, 0), rfl⟩
  have hπ : ‖h ρ π π‖ ≤ FamilyGap.hmax ρ := hG.2 ⟨(π, π), rfl⟩
  rw [norm_h_origin] at h0
  have hsq : ‖h ρ π π‖ ^ 2 = (2 - nu ρ) ^ 2 := by
    rw [norm_h_sq, q_pi_pi, p_pi_pi]; simp
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
  rw [abs_norm] at habs
  linarith [le_abs_self (2 - nu ρ)]

/-- **Continuity of `r_h(ρ)`** (main.tex 169, 615), on all of `ℝ`. -/
theorem continuous_r : Continuous FamilyGap.r := by
  show Continuous (fun ρ => FamilyGap.hmin ρ / FamilyGap.hmax ρ)
  exact continuous_hmin.div continuous_hmax (fun ρ => (by linarith [hmax_ge_one ρ]))

theorem hmin_zero : FamilyGap.hmin 0 = 0 := by
  have hL : IsLeast (range (FamilyGap.hnorm 0)) 0 := by
    refine ⟨⟨(0, 0), ?_⟩, ?_⟩
    · show ‖h 0 0 0‖ = 0
      rw [norm_h_origin]; unfold nu; norm_num
    · rintro _ ⟨z, rfl⟩
      exact norm_nonneg _
  exact hL.csInf_eq

theorem r_zero : FamilyGap.r 0 = 0 := by
  unfold FamilyGap.r; rw [hmin_zero, zero_div]

/-- `r_h(ρ) → 0` as `ρ → 0⁺` (main.tex 615). -/
theorem r_tendsto_zero : Tendsto FamilyGap.r (𝓝[>] 0) (𝓝 0) := by
  have := continuous_r.tendsto 0
  rw [r_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem sqrt_two_ok {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ √2) : ρ ^ 2 ≤ 1 / K := by
  have h1 : ρ ^ 2 ≤ √2 ^ 2 := pow_le_pow_left₀ hρ.le hρ2 2
  rw [Real.sq_sqrt (by norm_num)] at h1
  unfold K; norm_num; exact h1

/-- `r(√2) ≥ 7/16`. -/
theorem r_sqrt_two_ge : (7 : ℝ) / 16 ≤ FamilyGap.r √2 := by
  have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : √2 ^ 4 = (4 : ℝ) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]; norm_num
  have L := (r_bounds (by positivity) (sqrt_two_ok (by positivity) le_rfl)).2.1
  rw [hs, h4] at L
  norm_num at L
  linarith

/-- The members of the range one family for `0 < ρ ≤ √2` are in the class of `κ⁺_1` as far as
the files state it: `min |h_ρ| = ρ²/2 > 0` (nowhere vanishing) and every component has Fourier
support in `[-1, 1]²`. -/
theorem member_one {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ √2) :
    IsLeast (range (FamilyGap.hnorm ρ)) (ρ ^ 2 / 2) ∧ (∀ a c : ℝ, 0 < ‖h ρ a c‖) ∧
      ∀ i : Fin 3, ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ, h ρ x y i
        = ∑ m ∈ Finset.Icc (-1 : ℤ) 1, ∑ n ∈ Finset.Icc (-1 : ℤ) 1,
          (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re := by
  have hL := min_norm_h hρ (sqrt_two_ok hρ hρ2)
  refine ⟨hL, fun a c => ?_, fun i => ?_⟩
  · have : ρ ^ 2 / 2 ≤ ‖h ρ a c‖ := hL.2 ⟨(a, c), rfl⟩
    have : 0 < ρ ^ 2 / 2 := by positivity
    linarith
  · obtain ⟨c, hc⟩ := H_range 1 le_rfl ρ i
    refine ⟨c, fun x y => ?_⟩
    have e : h ρ x y i = H 1 ρ x y i := by rw [H, mult_one, one_smul]
    have := hc x y
    simp only [Nat.cast_one] at this
    rw [e, this]

/-- **Every small value of `r_h` is attained** (Theorem `thm:family`, main.tex 169; proof 615),
with the explicit `r₀ = 7/16`: every `x ∈ (0, 7/16]` is `r(ρ)` for some `ρ ∈ (0, √2]`, and that
member is nowhere vanishing with `min |h_ρ| = ρ²/2` and range one. -/
theorem r_every_small_value {x : ℝ} (hx : 0 < x) (hx7 : x ≤ 7 / 16) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ √2 ∧ FamilyGap.r ρ = x ∧
      IsLeast (range (FamilyGap.hnorm ρ)) (ρ ^ 2 / 2) ∧ (∀ a c : ℝ, 0 < ‖h ρ a c‖) ∧
      ∀ i : Fin 3, ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ, h ρ x y i
        = ∑ m ∈ Finset.Icc (-1 : ℤ) 1, ∑ n ∈ Finset.Icc (-1 : ℤ) 1,
          (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re := by
  obtain ⟨ρ, hρ, hρ2, hr⟩ := attain_small (by positivity) continuous_r.continuousOn r_tendsto_zero
    hx (hx7.trans r_sqrt_two_ge)
  exact ⟨ρ, hρ, hρ2, hr, member_one hρ hρ2⟩

/-- The briefed form (main.tex 169, proof 615): `r` is continuous on `(0, √2]`, tends to `0` at `0⁺`, and there is
`r₀ > 0` (namely `7/16`) with every `x ∈ (0, r₀]` a value `r(ρ)`, `ρ ∈ (0, √2]`. -/
theorem family_one_values :
    ContinuousOn FamilyGap.r (Ioc 0 √2) ∧ Tendsto FamilyGap.r (𝓝[>] 0) (𝓝 0) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x, 0 < x → x ≤ r₀ → ∃ ρ, 0 < ρ ∧ ρ ≤ √2 ∧ FamilyGap.r ρ = x :=
  ⟨continuous_r.continuousOn, r_tendsto_zero, 7 / 16, by norm_num, fun _ hx hx7 => by
    obtain ⟨ρ, hρ, hρ2, hr, -⟩ := r_every_small_value hx hx7
    exact ⟨ρ, hρ, hρ2, hr⟩⟩

/-- Small values come from small `ρ` (the form `κ⁺_1` uses, main.tex 133 and 169): for
`0 < ρ₁ ≤ √2` every `x ∈ (0, r ρ₁]` is `r ρ` for some `ρ ∈ (0, ρ₁]`. -/
theorem r_small_rho {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) {x : ℝ} (hx : 0 < x) (hxr : x ≤ FamilyGap.r ρ₁) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ FamilyGap.r ρ = x :=
  attain_small hρ₁ continuous_r.continuousOn r_tendsto_zero hx hxr

example : ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ FamilyGap.r ρ = 1 / 8 :=
  r_small_rho one_pos (by norm_num) (by
    have := (r_bounds one_pos rho_one_ok.2).2.1
    norm_num at this ⊢; linarith)

/-- Non-vacuity: the value `1/8` is attained by a member with `ρ ∈ (0, √2]`. -/
theorem one_eighth_attained : ∃ ρ, 0 < ρ ∧ ρ ≤ √2 ∧ FamilyGap.r ρ = 1 / 8 := by
  obtain ⟨ρ, hρ, hρ2, hr, -⟩ := r_every_small_value (x := 1 / 8) (by norm_num) (by norm_num)
  exact ⟨ρ, hρ, hρ2, hr⟩

/-- Where the range one family leaves the class: `h_2(π, 0) = 0`, so the field vanishes at
`ρ = 2` (and `r(2) = 0`). -/
theorem h_two_pi_zero : ‖h 2 π 0‖ = 0 := by
  have hsq : ‖h 2 π 0‖ ^ 2 = 0 := by
    rw [norm_h_sq, q_pi_zero, p_pi_zero]; unfold nu; norm_num
  exact pow_eq_zero_iff (two_ne_zero) |>.1 hsq

theorem r_two : FamilyGap.r 2 = 0 := by
  have hL : IsLeast (range (FamilyGap.hnorm 2)) 0 :=
    ⟨⟨(π, 0), h_two_pi_zero⟩, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
  unfold FamilyGap.r FamilyGap.hmin
  rw [hL.csInf_eq, zero_div]

/-! ## Range `d` -/

/-- `(ρ, k) ↦ |H_ρ(k)|` is jointly continuous. -/
theorem Hnorm_joint (d : ℕ) (hd : 1 ≤ d) : Continuous ↿(Hnorm d) := by
  have hc : Continuous (fun p : ℝ × (ℝ × ℝ) => torusCore p.2.1 p.2.2) := by
    unfold torusCore
    fun_prop
  have e : (fun p : ℝ × (ℝ × ℝ) => Hnorm d p.1 p.2) = fun p : ℝ × (ℝ × ℝ) =>
      ((chebFactor d).eval (torusCore p.2.1 p.2.2) + p.1 ^ 2 * eps d 1) *
        FamilyGap.hnorm p.1 p.2 := by
    funext p
    show ‖H d p.1 p.2.1 p.2.2‖ = _
    rw [norm_H d hd, mult, eps_eq_mul]
    rfl
  show Continuous (fun p : ℝ × (ℝ × ℝ) => Hnorm d p.1 p.2)
  rw [e]
  exact (((chebFactor d).continuous.comp hc).add
    ((continuous_fst.pow 2).mul continuous_const)).mul hnorm_joint

theorem range_Hnorm (d : ℕ) (ρ : ℝ) : range (Hnorm d ρ) = Hnorm d ρ '' Tsq :=
  range_eq_image_T (Hnorm_add_left d ρ) (Hnorm_add_right d ρ)

theorem continuous_Hmax (d : ℕ) (hd : 1 ≤ d) : Continuous (Hmax d) := by
  have e : Hmax d = fun ρ => sSup (Hnorm d ρ '' Tsq) :=
    funext fun ρ => by unfold Hmax; rw [range_Hnorm]
  rw [e]
  exact isCompact_Tsq.continuous_sSup (Hnorm_joint d hd)

theorem continuous_Hmin (d : ℕ) (hd : 1 ≤ d) : Continuous (Hmin d) := by
  have e : Hmin d = fun ρ => sInf (Hnorm d ρ '' Tsq) :=
    funext fun ρ => by unfold Hmin; rw [range_Hnorm]
  rw [e]
  exact isCompact_Tsq.continuous_sInf (Hnorm_joint d hd)

theorem Hmax_pos (d : ℕ) (hd : 1 ≤ d) {ρ : ℝ} (hρ : ρ ≠ 0) : 0 < Hmax d ρ := by
  have h0 : ‖H d ρ 0 0‖ ≤ Hmax d ρ := (Hmax_isGreatest d hd ρ).2 ⟨(0, 0), rfl⟩
  rw [norm_H_origin d hd] at h0
  have := eps_nonneg d ρ
  have : 0 < ρ ^ 2 := by positivity
  nlinarith

/-- **Continuity of the gap ratio of the range `d` family** on `ρ > 0` (needed implicitly for
`κ⁺_d`, main.tex 133, in the proof of Theorem `thm:rangeD`, lines 636 to 649). -/
theorem continuousOn_rD (d : ℕ) (hd : 1 ≤ d) : ContinuousOn (rD d) (Ioi 0) := by
  show ContinuousOn (fun ρ => Hmin d ρ / Hmax d ρ) (Ioi 0)
  exact (continuous_Hmin d hd).continuousOn.div (continuous_Hmax d hd).continuousOn
    (fun ρ hρ => (Hmax_pos d hd (ne_of_gt hρ)).ne')

/-- `rD d ρ → 0` as `ρ → 0⁺` (from `ratio_tendsto`, main.tex 648, item 4). -/
theorem rD_tendsto_zero (d : ℕ) (hd : 1 ≤ d) : Tendsto (rD d) (𝓝[>] 0) (𝓝 0) := by
  have hr := ratio_tendsto d hd
  have hq : Tendsto (fun ρ : ℝ => ρ ^ 2 * (d : ℝ) ^ 2 / 4) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ρ : ℝ => ρ ^ 2 * (d : ℝ) ^ 2 / 4) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ 2 * (d : ℝ) ^ 2 / 4)) :=
      (((continuous_pow 2).mul continuous_const).div_const 4).tendsto 0
    rw [zero_pow two_ne_zero, zero_mul, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hm := hr.mul hq
  rw [mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ0 : (ρ : ℝ) ≠ 0 := ne_of_gt hρ
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hne : ρ ^ 2 * (d : ℝ) ^ 2 / 4 ≠ 0 := by positivity
  exact div_mul_cancel₀ _ hne

/-- The members: for `ρ` where the minimum formula holds, `H d ρ` is nowhere vanishing and of
range `d`. -/
theorem member_d (d : ℕ) (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (hL : IsLeast (range (Hnorm d ρ)) ((1 + eps d ρ) * (ρ ^ 2 / 2))) :
    (∀ a c : ℝ, 0 < ‖H d ρ a c‖) ∧
      ∀ i : Fin 3, ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ, H d ρ x y i
        = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re := by
  refine ⟨fun a c => ?_, H_range d hd ρ⟩
  have h1 : (1 + eps d ρ) * (ρ ^ 2 / 2) ≤ ‖H d ρ a c‖ := hL.2 ⟨(a, c), rfl⟩
  have := eps_nonneg d ρ
  have : 0 < (1 + eps d ρ) * (ρ ^ 2 / 2) := by positivity
  linarith

/-- Helper (not a main theorem): attainment for a given `ρ₀` at which the minimum formula
(item 3 of the proof, main.tex 647) holds on `(0, ρ₀]`. The hypothesis is discharged by
`RangeDFamily.min_H` in `rangeD_every_small_value` and by `min_H_two` in
`two_one_hundredth_attained`. Since `ρ₀` may be shrunk, the realising `ρ` can be taken small. -/
theorem rangeD_attain_of (d : ℕ) (hd : 1 ≤ d) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hmin : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → IsLeast (range (Hnorm d ρ)) ((1 + eps d ρ) * (ρ ^ 2 / 2)))
    {x : ℝ} (hx : 0 < x) (hxr : x ≤ rD d ρ₀) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ rD d ρ = x ∧
      IsLeast (range (Hnorm d ρ)) ((1 + eps d ρ) * (ρ ^ 2 / 2)) ∧
      (∀ a c : ℝ, 0 < ‖H d ρ a c‖) ∧
      ∀ i : Fin 3, ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ, H d ρ x y i
        = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re := by
  obtain ⟨ρ, hρ, hρρ₀, hr⟩ := attain_small hρ₀
    ((continuousOn_rD d hd).mono (fun t ht => ht.1)) (rD_tendsto_zero d hd) hx hxr
  have hL := hmin ρ hρ hρρ₀
  exact ⟨ρ, hρ, hρρ₀, hr, hL, member_d d hd hρ hL⟩

theorem rD_pos_of (d : ℕ) (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (hL : IsLeast (range (Hnorm d ρ)) ((1 + eps d ρ) * (ρ ^ 2 / 2))) : 0 < rD d ρ := by
  unfold rD Hmin
  rw [hL.csInf_eq]
  have := eps_nonneg d ρ
  exact div_pos (by positivity) (Hmax_pos d hd hρ.ne')

/-- **Every small gap ratio is realised by the range `d` family** (Theorem `thm:rangeD`, proof
main.tex 636 to 649, as needed for `κ⁺_d`, line 133). For every `d ≥ 1` there are `ρ₀ > 0` and
`r₀ > 0` such that every `x ∈ (0, r₀]` equals `rD d ρ` for some `ρ ∈ (0, ρ₀]`, and that member
has `min |H| = (1 + ε)ρ²/2 > 0` (nowhere vanishing) and Fourier support in `[-d, d]²`.
`ρ₀` is the existential one of `RangeDFamily.min_H`; `r₀ = rD d ρ₀`. -/
theorem rangeD_every_small_value (d : ℕ) (hd : 1 ≤ d) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℝ, 0 < x → x ≤ r₀ →
      ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ rD d ρ = x ∧
        IsLeast (range (Hnorm d ρ)) ((1 + eps d ρ) * (ρ ^ 2 / 2)) ∧
        (∀ a c : ℝ, 0 < ‖H d ρ a c‖) ∧
        ∀ i : Fin 3, ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ, H d ρ x y i
          = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re := by
  obtain ⟨ρ₀, hρ₀, -, hall⟩ := min_H d hd
  have hmin : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → IsLeast (range (Hnorm d ρ)) ((1 + eps d ρ) * (ρ ^ 2 / 2)) :=
    fun ρ hρ hρρ₀ => (hall ρ hρ hρρ₀).1
  exact ⟨ρ₀, hρ₀, rD d ρ₀, rD_pos_of d hd hρ₀ (hmin ρ₀ hρ₀ le_rfl),
    fun x hx hxr => rangeD_attain_of d hd hρ₀ hmin hx hxr⟩

/-- The briefed form for the range `d` family (main.tex 133 and 636 to 649; item 4, line 648). -/
theorem family_d_values (d : ℕ) (hd : 1 ≤ d) :
    ContinuousOn (rD d) (Ioi 0) ∧ Tendsto (rD d) (𝓝[>] 0) (𝓝 0) ∧
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℝ, 0 < x → x ≤ r₀ →
        ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ rD d ρ = x ∧ ∀ a c : ℝ, 0 < ‖H d ρ a c‖ := by
  refine ⟨continuousOn_rD d hd, rD_tendsto_zero d hd, ?_⟩
  obtain ⟨ρ₀, hρ₀, r₀, hr₀, hall⟩ := rangeD_every_small_value d hd
  exact ⟨ρ₀, hρ₀, r₀, hr₀, fun x hx hxr => by
    obtain ⟨ρ, hρ, hρρ₀, hr, -, hpos, -⟩ := hall x hx hxr
    exact ⟨ρ, hρ, hρρ₀, hr, hpos⟩⟩

/-! ## Non-vacuity for `d = 2`: explicit `ρ₀ = 1/4`, `r₀ = 11/1024`, the value `1/100` -/

theorem Hmax_two_le : Hmax 2 (1 / 4) ≤ 3 := by
  obtain ⟨⟨z, hz⟩, -⟩ := Hmax_isGreatest 2 (by norm_num) (1 / 4)
  rw [← hz]
  show ‖H 2 (1 / 4) z.1 z.2‖ ≤ 3
  rw [norm_H 2 (by norm_num), mult, chebFactor_two_eval, eps_two]
  have hc := torusCore_mem_Icc z.1 z.2
  have hg := norm_h_le (ρ := 1 / 4) (by norm_num) z.1 z.2
  have hm0 : 0 ≤ (1 + torusCore z.1 z.2) / 2 + (1 / 4 : ℝ) ^ 2 / 2 := by
    have := hc.1; linarith
  have hm1 : (1 + torusCore z.1 z.2) / 2 + (1 / 4 : ℝ) ^ 2 / 2 ≤ 33 / 32 := by
    have := hc.2; norm_num; linarith
  have hn := norm_nonneg (h (1 / 4) z.1 z.2)
  calc ((1 + torusCore z.1 z.2) / 2 + (1 / 4 : ℝ) ^ 2 / 2) * ‖h (1 / 4) z.1 z.2‖
      ≤ 33 / 32 * (2 + (1 / 4 : ℝ) ^ 4 / 16) := mul_le_mul hm1 hg hn (by norm_num)
    _ ≤ 3 := by norm_num

theorem rD_two_ge : (11 : ℝ) / 1024 ≤ rD 2 (1 / 4) := by
  have hL := min_H_two (ρ := 1 / 4) (by norm_num) le_rfl
  have hM := Hmax_pos 2 (by norm_num) (ρ := 1 / 4) (by norm_num)
  unfold rD Hmin
  rw [hL.csInf_eq, eps_two, le_div_iff₀ hM]
  have := Hmax_two_le
  norm_num
  linarith

/-- Non-vacuity of `rangeD_attain_of` with all hypotheses discharged explicitly: the value
`1/100` is the gap ratio of a nowhere vanishing range `2` member with `ρ ∈ (0, 1/4]`. -/
theorem two_one_hundredth_attained :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ rD 2 ρ = 1 / 100 ∧ ∀ a c : ℝ, 0 < ‖H 2 ρ a c‖ := by
  obtain ⟨ρ, hρ, hρ4, hr, -, hpos, -⟩ := rangeD_attain_of 2 (by norm_num) (ρ₀ := 1 / 4)
    (by norm_num) (fun ρ hρ hρ4 => min_H_two hρ hρ4) (x := 1 / 100) (by norm_num)
    ((by norm_num : (1 : ℝ) / 100 ≤ 11 / 1024).trans rD_two_ge)
  exact ⟨ρ, hρ, hρ4, hr, hpos⟩

/-- Non-vacuity of `rangeD_every_small_value` at `d = 3`. -/
example : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ rD 3 ρ = r₀ / 2 := by
  obtain ⟨ρ₀, hρ₀, r₀, hr₀, hall⟩ := rangeD_every_small_value 3 (by norm_num)
  obtain ⟨ρ, hρ, hρρ₀, hr, -⟩ := hall (r₀ / 2) (by positivity) (by linarith)
  exact ⟨ρ₀, hρ₀, r₀, hr₀, ρ, hρ, hρρ₀, hr⟩

end Qgeo.FamilyValues

#print axioms Qgeo.FamilyValues.continuous_hmax
#print axioms Qgeo.FamilyValues.continuous_hmin
#print axioms Qgeo.FamilyValues.continuous_r
#print axioms Qgeo.FamilyValues.r_tendsto_zero
#print axioms Qgeo.FamilyValues.r_every_small_value
#print axioms Qgeo.FamilyValues.family_one_values
#print axioms Qgeo.FamilyValues.one_eighth_attained
#print axioms Qgeo.FamilyValues.r_small_rho
#print axioms Qgeo.FamilyValues.h_two_pi_zero
#print axioms Qgeo.FamilyValues.r_two
#print axioms Qgeo.FamilyValues.continuous_Hmax
#print axioms Qgeo.FamilyValues.continuousOn_rD
#print axioms Qgeo.FamilyValues.rD_tendsto_zero
#print axioms Qgeo.FamilyValues.rangeD_attain_of
#print axioms Qgeo.FamilyValues.rangeD_every_small_value
#print axioms Qgeo.FamilyValues.family_d_values
#print axioms Qgeo.FamilyValues.two_one_hundredth_attained
