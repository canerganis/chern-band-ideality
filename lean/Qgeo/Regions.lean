import Qgeo.RegionB2
import Qgeo.Enclosure
import Qgeo.Cert

/-!
# Region I (`0 < A < 1/2`: B3 and B1) and the tail (`A > 1`: B2' and B4)

app_kappa1.tex, proof of Proposition `appK:prop5`, Steps 3 and 4.

Deviations from the certificate, none of which changes a statement:
* B3 bounds `Λ = A L` by the finite geometric expansion (`Λ ≤ A ∑_{n<10} 1/(2n+1) + 1/42`)
  instead of `ln 200`.
* B4 bounds `L ≤ L(64) = arctan 8 / 8 < π/16 < 1/5` instead of an enclosure of `arctan 8`.
* B1 encloses `L₃(-g²)` by its series for `g < 1/2` and through `log` for `g ≥ 1/2`; B2'
  encloses `arctan` with `π` from Mathlib's `pi_gt_d20`, `pi_lt_d20`. The cells are produced by
  the same bisection as in the certificate.
* `j₂ > 0` is proved from the closed form on each range.
-/

noncomputable section

namespace Qgeo

open Real

/-! ## Cell soundness -/

theorem evalP_EImlist (τ M : ℝ) : evalP EImlist τ M = EI (-τ) M := by
  simp only [EImlist, evalP]; push_cast; unfold EI; ring

theorem okB1_sound (a b : ℚ) (h : okB1 a b = true) (τ : ℝ)
    (h1 : (a : ℝ) ^ 2 ≤ τ) (h2 : τ ≤ (b : ℝ) ^ 2) : EI (-τ) (L3 (-τ)) < 0 := by
  simp only [okB1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha0, hab⟩, hb1⟩, hM0⟩, hneg⟩ := h
  have ha0' : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb1' : (b : ℝ) < 1 := by exact_mod_cast hb1
  have hb2 : (b : ℝ) ^ 2 < 1 := by nlinarith
  obtain ⟨ma1, -⟩ := Menc_sound a ha0 (lt_of_le_of_lt hab hb1)
  obtain ⟨-, mb2⟩ := Menc_sound b (ha0.trans hab) hb1
  have m1 : L3 (-(a : ℝ) ^ 2) ≤ L3 (-τ) := by
    rw [L3_eq_I, L3_eq_I]; exact I_anti 3 (by linarith) (by linarith)
  have m2 : L3 (-τ) ≤ L3 (-(b : ℝ) ^ 2) := by
    rw [L3_eq_I, L3_eq_I]; exact I_anti 3 (by linarith) (by linarith)
  have hbox := le_hiP EImlist (x0 := a * a) (x1 := b * b) (y0 := (Menc a).1)
    (y1 := (Menc b).2) (x := τ) (y := L3 (-τ)) (by push_cast; positivity)
    (by push_cast; nlinarith) (by push_cast; nlinarith) (by exact_mod_cast hM0)
    (by linarith) (by linarith)
  rw [evalP_EImlist] at hbox
  have : ((hiP EImlist (a * a) (b * b) (Menc a).1 (Menc b).2 : ℚ) : ℝ) < 0 := by
    exact_mod_cast hneg
  linarith

/-- (B1): `E_I(t, L₃(t)) < 0` for `t ∈ [-(99/100)², 0]`, written with `τ = -t`. -/
theorem EI_neg_B1 {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ (99 / 100) ^ 2) : EI (-τ) (L3 (-τ)) < 0 :=
  bisect_sound okB1 (fun g => (g : ℝ) ^ 2) (fun τ => EI (-τ) (L3 (-τ)) < 0) okB1_sound 30 0
    (99 / 100) certB1 τ (by norm_num; linarith) (by norm_num; linarith)

theorem evalP_Wlist (ω ℓ : ℝ) : evalP Wlist ω ℓ = W ω ℓ := by
  simp only [Wlist, evalP]; push_cast; unfold W U V; ring

theorem okB2p_sound (a b : ℚ) (h : okB2p a b = true) (t : ℝ)
    (h1 : (a : ℝ) ^ 2 ≤ t) (h2 : t ≤ (b : ℝ) ^ 2) : 0 < W (2 / (1 + t)) (L t) := by
  simp only [okB2p, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha1, hab⟩, hL0⟩, hpos⟩ := h
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  obtain ⟨-, la2⟩ := Lenc_sound a ha1
  obtain ⟨lb1, -⟩ := Lenc_sound b (ha1.trans hab)
  have ht1 : 1 ≤ t := by nlinarith
  have m1 : L t ≤ L ((a : ℝ) ^ 2) := by
    rw [L_eq_I, L_eq_I]; exact I_anti 0 (by nlinarith) h1
  have m2 : L ((b : ℝ) ^ 2) ≤ L t := by
    rw [L_eq_I, L_eq_I]; exact I_anti 0 (by linarith) h2
  have w1 : 2 / (1 + (b : ℝ) * b) ≤ 2 / (1 + t) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
  have w2 : 2 / (1 + t) ≤ 2 / (1 + (a : ℝ) * a) :=
    div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  have hbox := loP_le Wlist (x0 := 2 / (1 + b * b)) (x1 := 2 / (1 + a * a)) (y0 := (Lenc b).1)
    (y1 := (Lenc a).2) (x := 2 / (1 + t)) (y := L t) (by push_cast; apply div_nonneg <;> nlinarith)
    (by push_cast; exact w1) (by push_cast; exact w2) (by exact_mod_cast hL0)
    (by linarith) (by linarith)
  rw [evalP_Wlist] at hbox
  have : (0 : ℝ) < ((loP Wlist (2 / (1 + b * b)) (2 / (1 + a * a)) (Lenc b).1 (Lenc a).2 : ℚ)
      : ℝ) := by exact_mod_cast hpos
  linarith

/-- (B2'): `W(2/(1+t), L(t)) > 0` for `t ∈ [1, 64]`. -/
theorem W_pos_B2p {t : ℝ} (h0 : 1 ≤ t) (h1 : t ≤ 64) : 0 < W (2 / (1 + t)) (L t) :=
  bisect_sound okB2p (fun h => (h : ℝ) ^ 2) (fun t => 0 < W (2 / (1 + t)) (L t)) okB2p_sound 30
    1 8 certB2p t (by norm_num; linarith) (by norm_num; linarith)

/-! ## `j₂ > 0` -/

theorem j2_pos_I {A : ℝ} (h0 : 0 < A) (h1 : A < 1 / 2) : 0 < j2 A := by
  have hA0 : A ≠ 0 := h0.ne'
  have ht0 : 2 * A - 1 ≠ 0 := by intro h; linarith
  have hL : L (2 * A - 1) = Lpoly (2 * A - 1) (L3 (2 * A - 1)) := L_eq (by linarith)
  have h := aj2 A (L3 (2 * A - 1)) hA0 ht0
  rw [← hL, ← j2_eq] at h
  have e : 2 * A - 1 = -(1 - 2 * A) := by ring
  have hM1 : L3 (2 * A - 1) ≤ 1 / ((1 - (1 - 2 * A)) * (2 * ((3 : ℕ) : ℝ) + 1)) := by
    rw [L3_eq_I, e]; exact I_neg_le 3 (by linarith) (by linarith)
  have hM0 : 1 / (2 * ((3 : ℕ) : ℝ) + 1) ≤ L3 (2 * A - 1) := by
    rw [L3_eq_I, e]; exact I_neg_ge 3 (by linarith) (by linarith)
  push_cast at hM1 hM0
  set M := L3 (2 * A - 1)
  have hAM : A * M ≤ 1 / 14 := by
    rw [show (1 : ℝ) - (1 - 2 * A) = 2 * A by ring, le_div_iff₀ (by positivity)] at hM1
    nlinarith
  have hM0' : 0 ≤ M := by linarith
  have hX : 4 * A * (1 - A) * (1 - 2 * A) ≤ 2 := by nlinarith
  have hX0 : 0 ≤ 4 * A * (1 - A) * (1 - 2 * A) := by
    have : 0 ≤ 1 - A := by linarith
    have : 0 ≤ 1 - 2 * A := by linarith
    positivity
  have hprod : (4 * A * (1 - A) * (1 - 2 * A)) * (A * M) ≤ 2 * (1 / 14) :=
    mul_le_mul hX hAM (by positivity) (by norm_num)
  have hrho : 2 / 3 ≤ rho2 (2 * A - 1) := by
    unfold rho2
    have hq : 0 < 3 * (2 * A - 1) ^ 2 - 5 * (2 * A - 1) + 12 := by nlinarith [sq_nonneg (2 * A - 1)]
    have hp : 0 < (2 * A - 1) + 1 := by linarith
    nlinarith [mul_pos hp hq]
  have hpos : 0 < A * j2 A := by
    rw [h]
    unfold sig2
    nlinarith
  exact pos_of_mul_pos_right hpos h0.le

theorem j2_pos_tail {A : ℝ} (h1 : 1 < A) : 0 < j2 A := by
  rw [j2_eq]
  unfold J2
  have hL : 0 ≤ L (2 * A - 1) := by rw [L_eq_I]; exact I_nonneg 0 (by linarith)
  have hd : 0 < (2 * A - 1) ^ 2 := pow_pos (by linarith) 2
  apply div_pos _ hd
  have a1 : 0 < 2 * (3 * A ^ 2 - 2 * A + 1) / (3 * A) := by
    apply div_pos <;> nlinarith
  have a2 : 0 ≤ 4 * A * (A - 1) * L (2 * A - 1) := by
    have : 0 ≤ A - 1 := by linarith
    have : 0 ≤ A := by linarith
    positivity
  linarith

/-! ## B3 -/

/-- `I m (-τ) ≤ ∑_{n<N} 1/(2n+2m+1) + I (m+N) (-τ)` for `0 ≤ τ ≤ 1`, with the sum `ser (-1) m N`. -/
theorem I_neg_le_ser {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    ∀ N m, I m (-τ) ≤ (ser (-1) m N : ℝ) + I (m + N) (-τ) := by
  intro N
  induction N with
  | zero => intro m; simp [ser]
  | succ N ih =>
    intro m
    have hs := I_step m (t := -τ) (by linarith)
    have hpos := I_neg_ge (m + 1) h0 h1
    have hnn : 0 ≤ I (m + 1) (-τ) := le_trans (by positivity) hpos
    have := ih (m + 1)
    rw [ser]
    push_cast
    rw [show m + 1 + N = m + (N + 1) by ring] at this
    nlinarith

def Y1list : List (ℕ × ℕ × ℚ) :=
  [(0, 0, (17/36)), (0, 1, (-8/3)), (1, 0, (-5/6)), (1, 1, (21/2)), (1, 2, 16),
   (2, 0, (-49/36)), (2, 1, (-179/6)), (2, 2, (-64)), (3, 0, (53/9)), (3, 1, (208/3)),
   (3, 2, 80), (4, 0, (-31/3)), (4, 1, (-74)), (4, 2, (-32)), (5, 0, (56/9)), (5, 1, (80/3))]

theorem evalP_Y1list (A Λ : ℝ) : evalP Y1list A Λ = Y1 A Λ := by
  simp only [Y1list, evalP]; push_cast; unfold Y1; ring

/-- `Λ₀ = (199/20000) · 2134/1000 + 1/42`. -/
def Lam0 : ℚ := 199 / 20000 * (2134 / 1000) + 1 / 42

/-- (B3): `Y₁(A, A L) > 0` for `0 < A ≤ 199/20000`. -/
theorem Y1_pos_B3 {A : ℝ} (h0 : 0 < A) (h1 : A ≤ 199 / 20000) : 0 < Y1 A (A * L (2 * A - 1)) := by
  have hτ0 : 0 ≤ 1 - 2 * A := by linarith
  have hτ1 : 1 - 2 * A < 1 := by linarith
  have e : 2 * A - 1 = -(1 - 2 * A) := by ring
  have hs := I_neg_le_ser hτ0 hτ1 10 0
  have hr := I_neg_le (0 + 10) hτ0 hτ1
  have hser : (ser (-1) 0 10 : ℚ) ≤ 2134 / 1000 := by norm_num [ser]
  have hser' : ((ser (-1) 0 10 : ℚ) : ℝ) ≤ 2134 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).mpr hser
    rwa [show ((2134 / 1000 : ℚ) : ℝ) = 2134 / 1000 by norm_num] at this
  have hL0 : 0 ≤ L (2 * A - 1) := by
    rw [L_eq_I, e]
    exact le_trans (by positivity) (I_neg_ge 0 hτ0 hτ1)
  have hLam : A * L (2 * A - 1) ≤ Lam0 := by
    rw [L_eq_I, e]
    have h2 : A * (1 / ((1 - (1 - 2 * A)) * (2 * ((0 + 10 : ℕ) : ℝ) + 1))) = 1 / 42 := by
      push_cast; field_simp; ring
    have h3 : A * I 0 (-(1 - 2 * A)) ≤ A * (2134 / 1000) + 1 / 42 := by
      have := mul_le_mul_of_nonneg_left (hs.trans (add_le_add hser' hr)) h0.le
      rw [mul_add, h2] at this
      linarith
    have : (Lam0 : ℝ) = 199 / 20000 * (2134 / 1000) + 1 / 42 := by norm_num [Lam0]
    rw [this]
    nlinarith
  have hbox := loP_le Y1list (x0 := 0) (x1 := 199 / 20000) (y0 := 0) (y1 := Lam0)
    (x := A) (y := A * L (2 * A - 1)) (by norm_num) (by push_cast; linarith)
    (by push_cast; linarith) (by norm_num) (by push_cast; positivity) hLam
  rw [evalP_Y1list] at hbox
  have hq : (0 : ℚ) < loP Y1list 0 (199 / 20000) 0 Lam0 := by norm_num [Y1list, loP, Lam0]
  have : (0 : ℝ) < ((loP Y1list 0 (199 / 20000) 0 Lam0 : ℚ) : ℝ) := by exact_mod_cast hq
  linarith

/-! ## B4 -/

def Ulist : List (ℕ × ℕ × ℚ) :=
  [(0, 0, (80/3)), (0, 1, (-32)), (1, 0, (-160/3)), (1, 1, 80), (2, 0, (53/3)), (2, 1, (-64)),
   (3, 0, (50/3)), (3, 1, 16), (4, 0, (-91/12)), (5, 0, (-1/12))]

def Vlist : List (ℕ × ℕ × ℚ) :=
  [(0, 0, (56/9)), (2, 0, (-33/2)), (3, 0, (121/6)), (4, 0, (-299/24)), (5, 0, (47/12)),
   (6, 0, (-31/72))]

theorem evalP_Ulist (ω ℓ : ℝ) : evalP Ulist ω ℓ = U ω ℓ := by
  simp only [Ulist, evalP]; push_cast; unfold U; ring

theorem evalP_Vlist (ω ℓ : ℝ) : evalP Vlist ω ℓ = V ω := by
  simp only [Vlist, evalP]; push_cast; unfold V; ring

/-- `L(t) < 1/5` for `t ≥ 64`: `L(t) ≤ L(64) = arctan 8 / 8 < π/16`. -/
theorem L_lt_B4 {t : ℝ} (ht : 64 ≤ t) : L t < 1 / 5 := by
  have hb := atan_bridge (h := 8) (by norm_num)
  have ha := arctan_lt_pi_div_two 8
  have hp := lt_piHi
  have hpi : (piHi : ℝ) = 314159265358979323847 / 10 ^ 20 := by norm_num [piHi]
  have hm : L t ≤ L ((8 : ℝ) ^ 2) := by
    rw [L_eq_I, L_eq_I]; exact I_anti 0 (by norm_num) (by norm_num; linarith)
  rw [hpi] at hp
  linarith

/-- (B4): `W(1/A, L) > 0` for `A ≥ 65/2`. -/
theorem W_pos_B4 {A : ℝ} (h1 : 65 / 2 ≤ A) : 0 < W (1 / A) (L (2 * A - 1)) := by
  have hL0 : 0 ≤ L (2 * A - 1) := by rw [L_eq_I]; exact I_nonneg 0 (by linarith)
  have hL1 := L_lt_B4 (t := 2 * A - 1) (by linarith)
  have hω0 : 0 < 1 / A := by positivity
  have hω1 : 1 / A ≤ 2 / 65 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hU := loP_le Ulist (x0 := 0) (x1 := 2 / 65) (y0 := 0) (y1 := 1 / 5) (x := 1 / A)
    (y := L (2 * A - 1)) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hV := loP_le Vlist (x0 := 0) (x1 := 2 / 65) (y0 := 0) (y1 := 0) (x := 1 / A)
    (y := 0) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num) (by norm_num) (by norm_num)
  rw [evalP_Ulist] at hU
  rw [evalP_Vlist] at hV
  have qU : (0 : ℚ) < loP Ulist 0 (2 / 65) 0 (1 / 5) := by norm_num [Ulist, loP]
  have qV : (0 : ℚ) < loP Vlist 0 (2 / 65) 0 0 := by norm_num [Vlist, loP]
  have rU : (0 : ℝ) < ((loP Ulist 0 (2 / 65) 0 (1 / 5) : ℚ) : ℝ) := by exact_mod_cast qU
  have rV : (0 : ℝ) < ((loP Vlist 0 (2 / 65) 0 0 : ℚ) : ℝ) := by exact_mod_cast qV
  unfold W
  have : 0 < 1 / A * V (1 / A) := mul_pos hω0 (by linarith)
  have : 0 ≤ L (2 * A - 1) * U (1 / A) (L (2 * A - 1)) := mul_nonneg hL0 (by linarith)
  linarith

/-! ## Assembly -/

/-- **Region I** (B3, B1): `κ(A) > 31/48` for `0 < A < 1/2`. -/
theorem kappa_region_I {A : ℝ} (h0 : 0 < A) (h1 : A < 1 / 2) : 31 / 48 < κ A := by
  have hA0 : A ≠ 0 := h0.ne'
  have ht0 : 2 * A - 1 ≠ 0 := by intro h; linarith
  have htneg : 2 * A - 1 < 0 := by linarith
  have hj2 := j2_pos_I h0 h1
  have hD : 0 < DI A (L (2 * A - 1)) := by
    rcases le_or_gt A (199 / 20000) with hA | hA
    · -- B3
      have hY := Y1_pos_B3 h0 hA
      have h := DI_tail A (L (2 * A - 1)) hA0 ht0
      have : 0 < A ^ 2 * (2 * A - 1) ^ 4 * DI A (L (2 * A - 1)) := by
        rw [h]; exact mul_pos h0 hY
      exact pos_of_mul_pos_right this (by positivity)
    · -- B1
      have hE := EI_neg_B1 (τ := 1 - 2 * A) (by linarith) (by nlinarith)
      rw [show -(1 - 2 * A) = 2 * A - 1 by ring] at hE
      have hL : L (2 * A - 1) = Lpoly (2 * A - 1) (L3 (2 * A - 1)) := L_eq (by linarith)
      have h := DI_eq A (L3 (2 * A - 1)) hA0 ht0
      rw [← hL] at h
      have : 0 < A ^ 2 * DI A (L (2 * A - 1)) := by
        rw [h]; exact mul_pos_of_neg_of_neg htneg hE
      exact pos_of_mul_pos_right this (sq_nonneg A)
  have hΦ : 31 / 96 < Φ A := by
    unfold Φ
    rw [j0_eq, j1_eq]
    rw [j2_eq] at hj2 ⊢
    exact lt_sub_div_of hj2 hD
  unfold κ
  rw [max_eq_left (by linarith)]
  linarith

/-- **Region II tail** (B2', B4): `κ(A) > 31/48` for `A > 1`. -/
theorem kappa_region_tail {A : ℝ} (h1 : 1 < A) : 31 / 48 < κ A := by
  have hApos : 0 < A := by linarith
  have hA0 : A ≠ 0 := hApos.ne'
  have ht0 : 2 * A - 1 ≠ 0 := by intro h; linarith
  have hj2 := j2_pos_tail h1
  have hW : 0 < W (1 / A) (L (2 * A - 1)) := by
    rcases le_or_gt A (65 / 2) with hA | hA
    · have := W_pos_B2p (t := 2 * A - 1) (by linarith) (by linarith)
      rwa [show 2 / (1 + (2 * A - 1)) = 1 / A by field_simp; ring] at this
    · exact W_pos_B4 hA.le
  have hD : 0 < DII A (L (2 * A - 1)) := by
    have h := DII_tail A (L (2 * A - 1)) hA0 ht0
    have : 0 < A ^ 2 * (2 * A - 1) ^ 4 * DII A (L (2 * A - 1)) := by
      rw [h]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  have hΦ : 31 / (192 * A) < Φ A := by
    unfold Φ
    rw [j0_eq, j1_eq]
    rw [j2_eq] at hj2 ⊢
    exact lt_sub_div_of hj2 hD
  unfold κ
  rw [max_eq_right (by linarith)]
  have e : 4 * A * (31 / (192 * A)) = 31 / 48 := by field_simp; ring
  rw [← e]
  exact mul_lt_mul_of_pos_left hΦ (by linarith)

end Qgeo
