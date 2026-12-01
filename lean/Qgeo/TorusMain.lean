import Qgeo.Holo

/-!
# Lemma `appK:closed` from the integral, and the 31/48 inequality from the integral

* `Jint_eq_jt`: for every real `A > 0` (including `A = 1/2`),
  `J(A, b) = π (j̃₀ + j̃₁ b + j̃₂ b²)` with `j̃_k` the forms of eq. `appK:33`. Stage 1 computes this
  on `1/2 < A < 1` (`Qgeo/Stage1.lean`); the identity theorem for the holomorphic functions
  `A ↦ J(A, b)` and `A ↦ π(j̃₀ + j̃₁ b + j̃₂ b²)` on `Re A > 0` (`Qgeo/Holo.lean`) extends it, as in
  the proof of the extension of Lemma `appK:closed` in app_kappa1.tex.
* `J_closed`: Lemma `appK:closed`, `J(A,b)/π = j₀ + j₁ b + j₂ b²` for `A > 0`, `A ≠ 1/2`.
* `J_half`: Proposition 3.2 (`prop:J` of main.tex): `J(b)/π = 23/40 - 22/15 b + 32/15 b²` at
  `A = 1/2`, and `min_b J = J(11/32) = 31π/96`.
* `kappaInt_gt`: `κ(A) > 31/48` with `Φ(A) = min_b J(A, b)/π` taken from the integral.
-/

noncomputable section

namespace Qgeo

open Real MeasureTheory Filter Topology

/-! ## The identity theorem -/

theorem Jc_differentiableOn (b : ℝ) : DifferentiableOn ℂ (fun A => Jc A b) {A : ℂ | 0 < A.re} :=
  fun _ hA => (Jc_hasDerivAt b hA).differentiableAt.differentiableWithinAt

theorem Rc_differentiableOn (b : ℝ) : DifferentiableOn ℂ (fun A => Rc A b) {A : ℂ | 0 < A.re} := by
  intro A hA
  have h0 := jtc_differentiableAt rho0c (fun A => -2 * (A - 1) ^ 2) (by unfold rho0c; fun_prop)
    (by fun_prop) hA
  have h1 := jtc_differentiableAt rho1c (fun A => -4 * (A - 1)) (by unfold rho1c; fun_prop)
    (by fun_prop) hA
  have h2 := jtc_differentiableAt rho2c (fun A => 4 * (A - 1)) (by unfold rho2c; fun_prop)
    (by fun_prop) hA
  unfold Rc
  exact ((h0.add (h1.mul_const _)).add (h2.mul_const _)).const_mul _ |>.differentiableWithinAt

theorem jt_eq_j {A : ℝ} (h0 : 0 < A) (h2 : A ≠ 1 / 2) :
    jt0 A = j0 A ∧ jt1 A = j1 A ∧ jt2 A = j2 A := by
  have hA0 : A ≠ 0 := h0.ne'
  have ht0 : 2 * A - 1 ≠ 0 := by intro h; apply h2; linarith
  have hL : L (2 * A - 1) = Lpoly (2 * A - 1) (L3 (2 * A - 1)) := L_eq (by linarith)
  have e0 := aj0 A (L3 (2 * A - 1)) hA0 ht0
  have e1 := aj1 A (L3 (2 * A - 1)) hA0 ht0
  have e2 := aj2 A (L3 (2 * A - 1)) hA0 ht0
  rw [← hL, ← j0_eq] at e0
  rw [← hL, ← j1_eq] at e1
  rw [← hL, ← j2_eq] at e2
  refine ⟨?_, ?_, ?_⟩
  · unfold jt0; rw [← e0]; field_simp
  · unfold jt1; rw [← e1]; field_simp
  · unfold jt2; rw [← e2]; field_simp

/-- Real points of `(1/2, 1)` accumulating at `3/4`. -/
theorem freq_real (P : ℂ → Prop) (hP : ∀ A : ℝ, 1 / 2 < A → A < 1 → P (A : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (3 / 4 : ℂ), P z := by
  have hu : Tendsto (fun n : ℕ => (3 / 4 : ℝ) + 1 / 8 * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (3 / 4 + 1 / 8 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 8 : ℝ)).const_add (3 / 4 : ℝ)
  rw [mul_zero, add_zero] at hu
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hc : Tendsto (fun n : ℕ => (((3 / 4 : ℝ) + 1 / 8 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop
      (𝓝 (((3 / 4 : ℝ) : ℂ))) := (Complex.continuous_ofReal.tendsto _).comp hu
  have e34 : (((3 / 4 : ℝ) : ℂ)) = (3 / 4 : ℂ) := by push_cast; ring
  rw [e34] at hc
  have hv : Tendsto (fun n : ℕ => (((3 / 4 : ℝ) + 1 / 8 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop
      (𝓝[≠] (3 / 4 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hc, Eventually.of_forall fun n => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro e
    rw [← e34] at e
    have := Complex.ofReal_injective e
    have := hpos n
    linarith
  refine hv.frequently (Frequently.of_forall fun n => hP _ ?_ ?_)
  · have := hpos n; linarith
  · have := hle n; linarith

theorem Jc_eq_Rc (b : ℝ) {A : ℂ} (hA : 0 < A.re) : Jc A b = Rc A b := by
  have hU : IsOpen {A : ℂ | 0 < A.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {A : ℂ | 0 < A.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hf := (Jc_differentiableOn b).analyticOnNhd hU
  have hg := (Rc_differentiableOn b).analyticOnNhd hU
  have h0 : (3 / 4 : ℂ) ∈ {A : ℂ | 0 < A.re} := by
    show (0 : ℝ) < (3 / 4 : ℂ).re
    norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 / 4 : ℂ), Jc z b = Rc z b := by
    refine freq_real _ fun A h1 h2 => ?_
    have hA0 : 0 < A := by linarith
    obtain ⟨e0, e1, e2⟩ := jt_eq_j hA0 (by intro e; rw [e] at h1; norm_num at h1)
    rw [Jc_real hA0, Rc_real hA0, Jint_stage1 h1 h2, e0, e1, e2]
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc h0 hfreq hA

/-! ## Lemma `appK:closed` and Proposition 3.2 from the integral -/

/-- `J(A, b) = π (j̃₀ + j̃₁ b + j̃₂ b²)` for every real `A > 0`, in the form of eq. `appK:33`. -/
theorem Jint_eq_jt {A : ℝ} (hA : 0 < A) (b : ℝ) :
    Jint A b = π * (jt0 A + jt1 A * b + jt2 A * b ^ 2) := by
  have h := Jc_eq_Rc b (A := (A : ℂ)) (by simpa using hA)
  rw [Jc_real hA, Rc_real hA] at h
  exact_mod_cast h

/-- `J(A, b)` is a genuine Lebesgue integral (the density is integrable). -/
theorem J_integrable (A b : ℝ) (hA : 0 < A) :
    IntegrableOn (fun k : ℝ × ℝ => Jdens A b k.1 k.2) square :=
  J_integrable' hA b

/-- **Lemma `appK:closed`**, from the integral: `J(A,b)/π = j₀ + j₁ b + j₂ b²`, `A > 0`,
`A ≠ 1/2`. -/
theorem J_closed (A b : ℝ) (hA : 0 < A) (h2 : A ≠ 1 / 2) :
    Jint A b / π = j0 A + j1 A * b + j2 A * b ^ 2 := by
  obtain ⟨e0, e1, e2⟩ := jt_eq_j hA h2
  rw [Jint_eq_jt hA, ← e0, ← e1, ← e2]
  field_simp [pi_ne_zero]

/-- **Proposition 3.2** (`prop:J` of main.tex): at `A = 1/2`,
`J(b)/π = 23/40 - 22/15 b + 32/15 b²`. -/
theorem J_half (b : ℝ) : Jint (1 / 2) b / π = 23 / 40 - 22 / 15 * b + 32 / 15 * b ^ 2 := by
  rw [Jint_eq_jt (by norm_num), jt0_half, jt1_half, jt2_half]
  field_simp [pi_ne_zero]
  ring

/-- The minimum over `b` of `J(1/2, b)` is `31π/96`, attained at `b = 11/32`. -/
theorem J_half_min : Jint (1 / 2) (11 / 32) = 31 * π / 96 := by
  have h := J_half (11 / 32)
  rw [div_eq_iff pi_ne_zero] at h
  rw [h]; ring

theorem J_half_ge (b : ℝ) : 31 * π / 96 ≤ Jint (1 / 2) b := by
  have h := J_half b
  rw [div_eq_iff pi_ne_zero] at h
  rw [h]
  have : 0 ≤ (b - 11 / 32) ^ 2 := sq_nonneg _
  nlinarith [pi_pos]

/-! ## The 31/48 inequality with `Φ` from the integral -/

/-- The minimum of a quadratic with positive leading coefficient. -/
theorem iInf_quad {a0 a1 a2 : ℝ} (h : 0 < a2) :
    ⨅ b : ℝ, (a0 + a1 * b + a2 * b ^ 2) = a0 - a1 ^ 2 / (4 * a2) := by
  have key : ∀ b : ℝ, a0 + a1 * b + a2 * b ^ 2
      = a0 - a1 ^ 2 / (4 * a2) + a2 * (b + a1 / (2 * a2)) ^ 2 := by
    intro b; field_simp; ring
  have lower : ∀ b : ℝ, a0 - a1 ^ 2 / (4 * a2) ≤ a0 + a1 * b + a2 * b ^ 2 := by
    intro b; rw [key b]; nlinarith [sq_nonneg (b + a1 / (2 * a2))]
  apply le_antisymm
  · calc ⨅ b : ℝ, (a0 + a1 * b + a2 * b ^ 2)
        ≤ a0 + a1 * (-a1 / (2 * a2)) + a2 * (-a1 / (2 * a2)) ^ 2 :=
          ciInf_le ⟨_, Set.forall_mem_range.mpr lower⟩ _
      _ = a0 - a1 ^ 2 / (4 * a2) := by rw [key]; ring
  · exact le_ciInf lower

/-- `j₂ > 0` for `1/2 < A ≤ 1` (the argument inside `kappa_B2`). -/
theorem j2_pos_B2 {A : ℝ} (h1 : 1 / 2 < A) (h2 : A ≤ 1) : 0 < j2 A := by
  have hApos : 0 < A := by linarith
  have hA0 : A ≠ 0 := hApos.ne'
  have ht0 : 2 * A - 1 ≠ 0 := by intro h; linarith
  have htpos : 0 < 2 * A - 1 := by linarith
  have hL : L (2 * A - 1) = Lpoly (2 * A - 1) (L3 (2 * A - 1)) := L_eq (by linarith)
  have hM0 := L3_nonneg htpos.le
  have h := aj2 A (L3 (2 * A - 1)) hA0 ht0
  rw [← hL, ← j2_eq] at h
  have hpos : 0 < A * j2 A := by
    rw [h]
    unfold rho2 sig2
    have e1 : 0 ≤ A ^ 2 * (1 - A) * (2 * A - 1) * L3 (2 * A - 1) := by
      have : 0 ≤ 1 - A := by linarith
      positivity
    nlinarith [sq_nonneg (2 * A - 1), pow_pos htpos 3]
  exact pos_of_mul_pos_right hpos hApos.le

/-- `j₂ > 0` for every `A > 0`, `A ≠ 1/2`. -/
theorem j2_pos {A : ℝ} (h0 : 0 < A) (h2 : A ≠ 1 / 2) : 0 < j2 A := by
  rcases lt_or_gt_of_ne h2 with h | h
  · exact j2_pos_I h0 h
  · rcases le_or_gt A 1 with h1 | h1
    · exact j2_pos_B2 h h1
    · exact j2_pos_tail h1

/-- The integral-defined `κ` is the closed-form `κ`. -/
theorem kappaInt_eq {A : ℝ} (h0 : 0 < A) (h2 : A ≠ 1 / 2) : kappaInt A = κ A := by
  have hΦ : PhiInt A = Φ A := by
    unfold PhiInt Φ
    simp_rw [J_closed A _ h0 h2]
    exact iInf_quad (j2_pos h0 h2)
  unfold kappaInt κ
  rw [hΦ]

/-- **The 31/48 inequality from the integral.** With `Φ(A) = min_b J(A, b)/π` and
`J(A, b) = ∫_𝕋 |∂_z(q_b/p_A)|²`, `κ(A) = max(2, 4A) Φ(A) > 31/48` for every `A > 0`,
`A ≠ 1/2`. -/
theorem kappaInt_gt (A : ℝ) (h0 : 0 < A) (h2 : A ≠ 1 / 2) : 31 / 48 < kappaInt A := by
  rw [kappaInt_eq h0 h2]
  exact kappa_gt A h0 h2

/-- At `A = 1/2` the integral-defined `κ` equals `31/48`. -/
theorem kappaInt_half : kappaInt (1 / 2) = 31 / 48 := by
  have hΦ : PhiInt (1 / 2) = 31 / 96 := by
    unfold PhiInt
    simp_rw [J_half]
    rw [show (fun b : ℝ => 23 / 40 - 22 / 15 * b + 32 / 15 * b ^ 2)
      = fun b : ℝ => (23 / 40 : ℝ) + (-22 / 15) * b + 32 / 15 * b ^ 2 by funext b; ring]
    rw [iInf_quad (by norm_num)]
    norm_num
  unfold kappaInt
  rw [hΦ]
  norm_num

/-- Proposition `appK:prop5` in full, with `Φ` from the integral. -/
theorem kappaInt_min {A : ℝ} (h0 : 0 < A) :
    31 / 48 ≤ kappaInt A ∧ (kappaInt A = 31 / 48 ↔ A = 1 / 2) := by
  by_cases h : A = 1 / 2
  · subst h; rw [kappaInt_half]; simp
  · have hk := kappaInt_gt A h0 h
    exact ⟨hk.le, ⟨fun e => absurd e hk.ne', fun e => absurd e h⟩⟩

end Qgeo

#print axioms Qgeo.J_integrable
#print axioms Qgeo.J_closed
#print axioms Qgeo.J_half_min
#print axioms Qgeo.J_half
#print axioms Qgeo.kappaInt_gt
#print axioms Qgeo.kappaInt_half
#print axioms Qgeo.kappaInt_min
