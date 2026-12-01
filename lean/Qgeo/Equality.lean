import Qgeo.Main

/-!
# The equality case `A = 1/2` (optional variant)

The closed forms of Lemma `appK:closed` divide by `(2A-1)²`, so at `A = 1/2` they are not defined
(in Lean they give `0`). Eq. `appK:33` writes them without that division:
`A j_k = ρ̂_k(t) - A² σ̂_k t L₃(t)`, `t = 2A - 1`, which makes sense at `t = 0`.

* `jt0`, `jt1`, `jt2`, `Φt`, `κt`: the forms of eq. `appK:33`.
* `kappat_eq`: `κt A = κ A` for `A > 0`, `A ≠ 1/2`.
* `kappat_half`: `κt (1/2) = 31/48`.
* `kappat_min`: `31/48 ≤ κt A` for `A > 0`, with equality iff `A = 1/2`
  (the full statement of Proposition `appK:prop5` for these forms; that they equal the torus
  integrals, also at `A = 1/2`, is `Jint_eq_jt` in `Qgeo/TorusMain.lean`).
* `kappa_tendsto_half`: the closed-form `κ` tends to `31/48` as `A → 1/2`, `A ≠ 1/2`; so `κt` is
  the continuous extension of `κ`, not an arbitrary choice at `1/2`.
-/

noncomputable section

namespace Qgeo

open Filter Topology

def jt0 (A : ℝ) : ℝ := (rho0 (2 * A - 1) - A ^ 2 * sig0 A * (2 * A - 1) * L3 (2 * A - 1)) / A
def jt1 (A : ℝ) : ℝ := (rho1 (2 * A - 1) - A ^ 2 * sig1 A * (2 * A - 1) * L3 (2 * A - 1)) / A
def jt2 (A : ℝ) : ℝ := (rho2 (2 * A - 1) - A ^ 2 * sig2 A * (2 * A - 1) * L3 (2 * A - 1)) / A
def Φt (A : ℝ) : ℝ := jt0 A - jt1 A ^ 2 / (4 * jt2 A)
def κt (A : ℝ) : ℝ := max 2 (4 * A) * Φt A

theorem kappat_eq {A : ℝ} (h0 : 0 < A) (h1 : A ≠ 1 / 2) : κt A = κ A := by
  have hA0 : A ≠ 0 := h0.ne'
  have ht0 : 2 * A - 1 ≠ 0 := by intro h; apply h1; linarith
  have hL : L (2 * A - 1) = Lpoly (2 * A - 1) (L3 (2 * A - 1)) := L_eq (by linarith)
  have e0 := aj0 A (L3 (2 * A - 1)) hA0 ht0
  have e1 := aj1 A (L3 (2 * A - 1)) hA0 ht0
  have e2 := aj2 A (L3 (2 * A - 1)) hA0 ht0
  rw [← hL, ← j0_eq] at e0
  rw [← hL, ← j1_eq] at e1
  rw [← hL, ← j2_eq] at e2
  have f0 : jt0 A = j0 A := by unfold jt0; rw [← e0]; field_simp
  have f1 : jt1 A = j1 A := by unfold jt1; rw [← e1]; field_simp
  have f2 : jt2 A = j2 A := by unfold jt2; rw [← e2]; field_simp
  unfold κt Φt κ Φ
  rw [f0, f1, f2]

theorem jt0_half : jt0 (1 / 2) = 23 / 40 := by norm_num [jt0, rho0, sig0]
theorem jt1_half : jt1 (1 / 2) = -22 / 15 := by norm_num [jt1, rho1, sig1]
theorem jt2_half : jt2 (1 / 2) = 32 / 15 := by norm_num [jt2, rho2, sig2]

theorem kappat_half : κt (1 / 2) = 31 / 48 := by
  unfold κt Φt
  rw [jt0_half, jt1_half, jt2_half]
  norm_num

/-- Proposition `appK:prop5` in full, for the forms of eq. `appK:33` (their identification with
the torus integrals is `Jint_eq_jt` in `Qgeo/TorusMain.lean`). -/
theorem kappat_min {A : ℝ} (h0 : 0 < A) : 31 / 48 ≤ κt A ∧ (κt A = 31 / 48 ↔ A = 1 / 2) := by
  by_cases h : A = 1 / 2
  · subst h; rw [kappat_half]; simp
  · have hk := kappa_gt A h0 h
    rw [← kappat_eq h0 h] at hk
    exact ⟨hk.le, ⟨fun e => absurd e hk.ne', fun e => absurd e h⟩⟩

/-! ## Continuity at `A = 1/2` -/

/-- `|L₃(t) - 1/7| ≤ (2/9)|t|` for `|t| ≤ 1/2`, from `L₃(t) = 1/7 - t I₄(t)`. -/
theorem L3_near0 {t : ℝ} (ht : |t| ≤ 1 / 2) : |L3 t - 1 / 7| ≤ 2 / 9 * |t| := by
  rw [abs_le] at ht
  have hI : 0 ≤ I 4 t ∧ I 4 t ≤ 2 / 9 := by
    rcases le_total 0 t with h | h
    · refine ⟨I_nonneg 4 h, (I_le 4 h).trans (by norm_num)⟩
    · have hτ : 0 ≤ -t := by linarith
      have a := I_neg_ge 4 hτ (by linarith)
      have b := I_neg_le 4 hτ (by linarith)
      rw [neg_neg] at a b
      push_cast at a b
      refine ⟨le_trans (by norm_num) a, b.trans ?_⟩
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
  have hs := I_step 3 (t := t) (by linarith)
  rw [L3_eq_I, hs]
  push_cast
  rw [show (1 : ℝ) / (2 * 3 + 1) - t * I (3 + 1) t - 1 / 7 = -(t * I 4 t) by norm_num]
  rw [abs_neg, abs_mul, abs_of_nonneg hI.1]
  nlinarith [abs_nonneg t]

theorem L3_zero : L3 0 = 1 / 7 := by
  have := L3_near0 (t := 0) (by norm_num)
  simp only [abs_zero, mul_zero] at this
  linarith [abs_nonneg (L3 0 - 1 / 7), abs_nonpos_iff.mp this]

theorem L3_continuousAt_zero : ContinuousAt L3 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (1 / 2) ε, by positivity, fun {x} hx => ?_⟩
  rw [Real.dist_eq, sub_zero] at hx
  rw [Real.dist_eq, L3_zero]
  have h1 : |x| ≤ 1 / 2 := (lt_of_lt_of_le hx (min_le_left _ _)).le
  have h2 : |x| < ε := lt_of_lt_of_le hx (min_le_right _ _)
  calc |L3 x - 1 / 7| ≤ 2 / 9 * |x| := L3_near0 h1
    _ < ε := by nlinarith [abs_nonneg x]

theorem L3_comp_continuousAt : ContinuousAt (fun A : ℝ => L3 (2 * A - 1)) (1 / 2) := by
  have hf : ContinuousAt (fun A : ℝ => 2 * A - 1) (1 / 2) :=
    (by fun_prop : Continuous fun A : ℝ => 2 * A - 1).continuousAt
  have h := ContinuousAt.comp_of_eq (g := L3) (f := fun A : ℝ => 2 * A - 1) (x := 1 / 2)
    (y := 0) L3_continuousAt_zero hf (by norm_num)
  exact h

/-- `(ρ(2A-1) - A² σ(A) (2A-1) L₃(2A-1)) / A` is continuous at `1/2` for polynomial `ρ`, `σ`. -/
theorem jt_continuousAt (ρ σ : ℝ → ℝ) (hρ : Continuous ρ) (hσ : Continuous σ) :
    ContinuousAt (fun A : ℝ => (ρ (2 * A - 1) - A ^ 2 * σ A * (2 * A - 1) * L3 (2 * A - 1)) / A)
      (1 / 2) := by
  have h1 : Continuous fun A : ℝ => ρ (2 * A - 1) := hρ.comp (by fun_prop)
  have h2 : Continuous fun A : ℝ => A ^ 2 * σ A * (2 * A - 1) := by fun_prop
  exact (h1.continuousAt.sub (h2.continuousAt.mul L3_comp_continuousAt)).div
    continuousAt_id (by norm_num)

theorem jt0_continuousAt : ContinuousAt jt0 (1 / 2) :=
  jt_continuousAt rho0 sig0 (by unfold rho0; fun_prop) (by unfold sig0; fun_prop)
theorem jt1_continuousAt : ContinuousAt jt1 (1 / 2) :=
  jt_continuousAt rho1 sig1 (by unfold rho1; fun_prop) (by unfold sig1; fun_prop)
theorem jt2_continuousAt : ContinuousAt jt2 (1 / 2) :=
  jt_continuousAt rho2 sig2 (by unfold rho2; fun_prop) (by unfold sig2; fun_prop)

theorem kappat_continuousAt : ContinuousAt κt (1 / 2) := by
  have cΦ : ContinuousAt Φt (1 / 2) :=
    jt0_continuousAt.sub ((jt1_continuousAt.pow 2).div (continuousAt_const.mul jt2_continuousAt)
      (by rw [jt2_half]; norm_num))
  have cm : ContinuousAt (fun A : ℝ => max 2 (4 * A)) (1 / 2) :=
    (by fun_prop : Continuous fun A : ℝ => max 2 (4 * A)).continuousAt
  exact cm.mul cΦ

/-- The closed-form `κ` of Lemma `appK:closed` tends to `31/48` as `A → 1/2`. -/
theorem kappa_tendsto_half : Tendsto κ (𝓝[≠] (1 / 2)) (𝓝 (31 / 48)) := by
  have h := kappat_continuousAt.tendsto
  rw [kappat_half] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  have hpos : ∀ᶠ A in 𝓝[≠] (1 / 2 : ℝ), 0 < A :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hpos, self_mem_nhdsWithin] with A hA hne
  exact kappat_eq hA hne

end Qgeo

#print axioms Qgeo.kappat_min
#print axioms Qgeo.kappa_tendsto_half
