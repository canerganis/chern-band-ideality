import Qgeo.EulerRouteAInt
import Qgeo.EulerRayDisc
import Qgeo.EulerRayDiscNorms

/-!
Controls for `EulerMomentTrig.lean`, `EulerRouteAInt.lean` and `EulerRayDisc.lean`: each theorem below
is a main statement with one change and the original proof text. Every one of them must fail to
compile (one error each).

Changed statements that are false (falsity proved in Lean, in `EulerRouteAIntCheck.lean`,
`EulerMomentTrig.lean` or `EulerRayDiscCheck.lean`):
* `moment_noweight`: weight `|t|` dropped (`moment_noweight_false`).
* `integral_sq_poly_noweight`: weight `|t|` dropped (`integral_sq_poly_noweight_false`).
* `sq_le_2q`: (T) with `2q` in place of `2q+1` (`EulerMomentTrig.T_2q_false`, Dirichlet kernel).
* `T_classical_2q`: classical (T) with `2q` (`T_classical_2q_false`).
* `ptG_S_15`: `G² ≤ 15 S²` (`ptG_S_15_false`).
* `ptG_R_15`: `G² ≤ 15 |R|²` (`ptG_R_15_false`).
* `ptK_R_3`: `K² ≤ 3 |R|²` (`ptK_R_3_false`).
* `rayMean_eq_disc_2pi`: `1/(2π)` in place of `1/π` (`rayMean_eq_disc_2pi_false`).
* `rho2_eq_disc_2pi`: `1/(2π)` in place of `1/π` (`rho2_eq_disc_2pi_false`).

Changed statements whose truth is not decided here (only this proof fails):
* `hG_of_rho_8`, `hK_of_rho_8`: factor `8` instead of `2q+1 = 9`.
* `hG_of_sigma_10`: factor `10` instead of `2q+1 = 11`.
* `lemma41_int_7509`, `lemma41_C14_int_7999`, `lemma42_int_5999`: constant lowered by one.
* `lemma44_i_int_N`, `lemma44_ii_int_U`: `N²`, `U²` instead of `(2N)²`, `(2U)²`.
* `tp_Gc2_deg3`, `tp_Kc2_deg3`: degree `3` instead of `4` (`P ∈ 𝒫₂`).
* `tp_Gc_deg4`: degree `4` instead of `5` (`P ∈ 𝒫₃`).
* `rayMean_RsqF_eq_disc_2pi`, `rayMean_DsqF_eq_disc_2pi`: `1/(2π)` in place of `1/π`.
-/

open scoped Real
open Polynomial
open EulerLocal EulerRouteA EulerMomentTrig EulerRouteAInt EulerRayDisc EulerRayDiscNorms

namespace ControlRouteAInt

theorem moment_noweight (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, t ^ k = if k % 2 = 0 then 2 / ((k : ℝ) + 2) else 0 := by
  have hc : Continuous (fun t : ℝ => t ^ k * |t|) := by fun_prop
  have h1 : ∫ t in (-1 : ℝ)..0, t ^ k * |t| = ∫ t in (-1 : ℝ)..0, -(t ^ (k + 1)) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [abs_of_nonpos ht.2, pow_succ]
    ring
  have h2 : ∫ t in (0 : ℝ)..1, t ^ k * |t| = ∫ t in (0 : ℝ)..1, t ^ (k + 1) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [abs_of_nonneg ht.1, pow_succ]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), h1, h2, intervalIntegral.integral_neg, integral_pow, integral_pow]
  have hz : (0 : ℝ) ^ (k + 1 + 1) = 0 := zero_pow (by omega)
  have hm : (-1 : ℝ) ^ (k + 1 + 1) = (-1) ^ k := by rw [pow_succ, pow_succ]; ring
  rw [hz, hm, one_pow]
  push_cast
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_left h, (Nat.even_iff.2 h).neg_one_pow]
    ring
  · rw [ite_eq_right (by omega), (Nat.odd_iff.2 h).neg_one_pow]
    ring

theorem integral_sq_poly_noweight (n : ℕ) (q : ℕ → ℝ) :
    ∫ t in (-1 : ℝ)..1, (∑ i ∈ Finset.range (n + 1), q i * t ^ i) ^ 2
      = EulerGram.gramForm n q := by
  have expand : ∀ t : ℝ, (∑ i ∈ Finset.range (n + 1), q i * t ^ i) ^ 2 * |t|
      = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (q i * q j) * (t ^ (i + j) * |t|) := by
    intro t
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add]
    ring
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => by fun_prop)).intervalIntegrable _ _)]
  unfold EulerGram.gramForm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (by fun_prop : Continuous fun t : ℝ => q i * q j * (t ^ (i + j) * |t|)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [intervalIntegral.integral_const_mul, moment_gram]
  ring

theorem sq_le_2q {q : ℕ} {f : ℝ → ℝ} (h : TP q f) (θ₀ : ℝ) :
    f θ₀ ^ 2 ≤ (2 * (q : ℝ)) * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, f θ ^ 2) := by
  obtain ⟨P, hP, hf⟩ := h
  rw [parseval P hP hf]
  have hN : P.natDegree < 2 * q + 1 := by omega
  have h1 : |f θ₀| ≤ ∑ j ∈ Finset.range (2 * q + 1), ‖P.coeff j‖ := by
    have e1 : ‖(f θ₀ : ℂ) * Complex.exp (θ₀ * Complex.I) ^ q‖ = |f θ₀| := by
      rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    rw [← e1, hf θ₀, eval_eq_sum_range' hN]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_)))
    rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (2 * q + 1)) (f := fun j => ‖P.coeff j‖)
  rw [Finset.card_range] at h2
  push_cast at h2
  calc f θ₀ ^ 2 = |f θ₀| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ j ∈ Finset.range (2 * q + 1), ‖P.coeff j‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2

theorem ptG_S_15 (M : Sym3) (u0 u1 t : ℝ) (ht : |t| ≤ 1) :
    ((1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t))) ^ 2
      ≤ 15 * dot (sF u0 u1 t) (mv M (mF u0 u1 t)) ^ 2 := by
  have h := one_add_sq_le ht
  have h0 : 0 ≤ (1 + t ^ 2) ^ 2 := by positivity
  have e : ((1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t))) ^ 2
      = ((1 + t ^ 2) ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t)) ^ 2 := by ring
  rw [e]
  have h4 : ((1 + t ^ 2) ^ 2) ^ 2 ≤ 16 := by nlinarith
  exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)

theorem ptK_R_3 (M : Sym3) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (ht : |t| ≤ 1) :
    ((1 + t ^ 2) * dot (vF u0 u1) (mv M (mF u0 u1 t))) ^ 2 ≤ 3 * nsq (Rv M (mF u0 u1 t)) := by
  have h := one_add_sq_le ht
  have h2 := R_decomp M u0 u1 t hu
  have hK := sq_nonneg (dot (vF u0 u1) (mv M (mF u0 u1 t)))
  have hS := sq_nonneg (dot (sF u0 u1 t) (mv M (mF u0 u1 t)))
  have e : ((1 + t ^ 2) * dot (vF u0 u1) (mv M (mF u0 u1 t))) ^ 2
      = (1 + t ^ 2) ^ 2 * dot (vF u0 u1) (mv M (mF u0 u1 t)) ^ 2 := by ring
  rw [e, h2]
  nlinarith [mul_le_mul_of_nonneg_right h hK]

theorem hG_of_rho_8 (P : Poly3) (hP : InP2 P) :
    ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 6, Gc P u0 u1 i ^ 2 ≤ 8 * 6480 * (4 * rho P) ^ 2 := by
  intro u0 u1 hu i hi
  obtain ⟨θ₀, hcos, hsin⟩ := exists_angle hu
  have hTP := tp_Gc2 P hP i (by omega)
  have hT := hTP.sq_le θ₀
  rw [hcos, hsin] at hT
  have hmean : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Gc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ rayMean (fun θ t => 6480 * (16 * Rsq P θ t)) :=
    mean_le_rayMean (hTP.continuous.pow 2)
      (continuous_const.mul (continuous_const.mul (Rsq_cont P)))
      (fun θ => (G_angle P hP θ i hi).trans (le_of_eq (integral_const_mul' _ _)))
  rw [rayMean_const_mul, rayMean_const_mul] at hmean
  have key : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Gc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ 6480 * (16 * rho P ^ 2) := by
    rw [← rho_sq]
    exact hmean
  have h9 : (2 * ((4 : ℕ) : ℝ) + 1) = 9 := by norm_num
  rw [h9] at hT
  calc Gc P u0 u1 i ^ 2 ≤ 9 * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
        Gc P (Real.cos θ) (Real.sin θ) i ^ 2) := hT
    _ ≤ 9 * (6480 * (16 * rho P ^ 2)) := mul_le_mul_of_nonneg_left key (by norm_num)
    _ = 9 * 6480 * (4 * rho P) ^ 2 := by ring

theorem lemma41_int_7509 (P : Poly3) (hP : InP2 P) (t u0 u1 : ℝ) (ht : |t| ≤ 1)
    (hu : u0 ^ 2 + u1 ^ 2 = 1) (w : V3) :
    nsq (mv (eval P (t * u0) (t * u1)) (piU u0 u1 w)) ≤ (7509 * rho P) ^ 2 * nsq w :=
  lemma41 P hP (rho P) (Real.sqrt_nonneg _) (hG_of_rho P hP) (hK_of_rho P hP) t u0 u1 ht hu w

theorem lemma44_i_int_N (M : ℝ × ℝ → Sym3) (n : ℝ × ℝ → V3) (μ : ℝ × ℝ → ℝ) (N : ℝ)
    (hM : CS M) (hn : CV n)
    (hnn : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → nsq (n z) = 1)
    (heig : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → mv (M z) (n z) = smul (μ z) (n z))
    (hN : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → ∀ w : V3, nsq (mv (M z) w) ≤ N ^ 2 * nsq w) :
    rayMean (RsqF M) ≤ N ^ 2 * rayMean (DsqF n) := by
  rw [← rayMean_const_mul]
  refine rayMean_mono (RsqF_cont hM) (continuous_const.mul (DsqF_cont hn)) (fun θ t ht => ?_)
  have hz := ray_in_disc (θ := θ) ht
  exact lemma44_i _ (Real.cos θ) (Real.sin θ) t (Real.cos_sq_add_sin_sq θ) _ _ N
    (hnn _ hz) (heig _ hz) (hN _ hz)

theorem tp_Gc2_deg3 (P : Poly3) (hP : InP2 P) (i : ℕ) (hi : i ≤ 7) :
    TP 3 (fun θ => Gc P (Real.cos θ) (Real.sin θ) i) := by
  have A : ∀ k ≤ 2, TP 3 (fun θ => ak P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_ak P (by omega : k ≤ 3)).mono (by omega)
  have B : ∀ k ≤ 2, TP 3 (fun θ => bk P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_bk P (by omega : k ≤ 3)).mono (by omega)
  have a3 : ∀ u0 u1 : ℝ, ak P u0 u1 3 = 0 := fun u0 u1 => (dirS3_zero P hP u0 u1).1
  have b3 : ∀ u0 u1 : ℝ, bk P u0 u1 3 = 0 := fun u0 u1 => (dirS3_zero P hP u0 u1).2.1
  interval_cases i <;> simp only [Gc, a3, b3, mul_zero, sub_zero, add_zero, zero_add] <;>
    repeat' (first
      | ((with_reducible refine A _ ?_); norm_num)
      | ((with_reducible refine B _ ?_); norm_num)
      | with_reducible exact (TP.const 0).mono (Nat.zero_le 3)
      | with_reducible apply TP.add
      | with_reducible apply TP.sub
      | with_reducible apply TP.smul)

theorem ptG_R_15 (M : Sym3) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (ht : |t| ≤ 1) :
    ((1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t))) ^ 2
      ≤ 15 * nsq (Rv M (mF u0 u1 t)) := by
  have h1 := ptG_S M u0 u1 t ht
  have h2 := R_decomp M u0 u1 t hu
  have h3 := sq_nonneg (dot (vF u0 u1) (mv M (mF u0 u1 t)))
  rw [h2]
  linarith

theorem hK_of_rho_8 (P : Poly3) (hP : InP2 P) :
    ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 4, Kc P u0 u1 i ^ 2 ≤ 8 * 192 * (2 * rho P) ^ 2 := by
  intro u0 u1 hu i hi
  obtain ⟨θ₀, hcos, hsin⟩ := exists_angle hu
  have hTP := tp_Kc2 P hP i (by omega)
  have hT := hTP.sq_le θ₀
  rw [hcos, hsin] at hT
  have hmean : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Kc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ rayMean (fun θ t => 192 * (4 * Rsq P θ t)) :=
    mean_le_rayMean (hTP.continuous.pow 2)
      (continuous_const.mul (continuous_const.mul (Rsq_cont P)))
      (fun θ => (K_angle P hP θ i hi).trans (le_of_eq (integral_const_mul' _ _)))
  rw [rayMean_const_mul, rayMean_const_mul] at hmean
  have key : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Kc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ 192 * (4 * rho P ^ 2) := by
    rw [← rho_sq]
    exact hmean
  have h9 : (2 * ((4 : ℕ) : ℝ) + 1) = 9 := by norm_num
  rw [h9] at hT
  calc Kc P u0 u1 i ^ 2 ≤ 9 * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
        Kc P (Real.cos θ) (Real.sin θ) i ^ 2) := hT
    _ ≤ 9 * (192 * (4 * rho P ^ 2)) := mul_le_mul_of_nonneg_left key (by norm_num)
    _ = 9 * 192 * (2 * rho P) ^ 2 := by ring

theorem hG_of_sigma_10 (P : Poly3) (hP : InP3 P) :
    ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 7,
      Gc P u0 u1 i ^ 2 ≤ 10 * 29400 * (4 * sigma P) ^ 2 := by
  intro u0 u1 hu i hi
  obtain ⟨θ₀, hcos, hsin⟩ := exists_angle hu
  have hTP := tp_Gc P i hi
  have hT := hTP.sq_le θ₀
  rw [hcos, hsin] at hT
  have hmean : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Gc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ rayMean (fun θ t => 29400 * (16 * Ssq P θ t)) :=
    mean_le_rayMean (hTP.continuous.pow 2)
      (continuous_const.mul (continuous_const.mul (Ssq_cont P)))
      (fun θ => (S_angle P hP θ i hi).trans (le_of_eq (integral_const_mul' _ _)))
  rw [rayMean_const_mul, rayMean_const_mul] at hmean
  have key : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Gc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ 29400 * (16 * sigma P ^ 2) := by
    rw [← sigma_sq]
    exact hmean
  have h11 : (2 * ((5 : ℕ) : ℝ) + 1) = 11 := by norm_num
  rw [h11] at hT
  calc Gc P u0 u1 i ^ 2 ≤ 11 * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
        Gc P (Real.cos θ) (Real.sin θ) i ^ 2) := hT
    _ ≤ 11 * (29400 * (16 * sigma P ^ 2)) := mul_le_mul_of_nonneg_left key (by norm_num)
    _ = 11 * 29400 * (4 * sigma P) ^ 2 := by ring

theorem lemma41_C14_int_7999 (P : Poly3) (hP : InP2 P) (t u0 u1 : ℝ) (ht : |t| ≤ 1)
    (hu : u0 ^ 2 + u1 ^ 2 = 1) (w : V3) :
    nsq (mv (eval P (t * u0) (t * u1)) (piU u0 u1 w)) ≤ (7999 * rho P) ^ 2 * nsq w :=
  lemma41_C14 P hP (rho P) (Real.sqrt_nonneg _) (hG_of_rho P hP) (hK_of_rho P hP) t u0 u1 ht hu w

theorem lemma42_int_5999 (P : Poly3) (hP : InP3 P) :
    (∀ w : V3, |qf (eval P 0 0) w.x w.y w.z| ≤ 6000 * sigma P * nsq w) ∧
    (∀ w : V3, nsq (mv (eval P 0 0) w) ≤ (5999 * sigma P) ^ 2 * nsq w) :=
  lemma42 P hP (sigma P) (Real.sqrt_nonneg _) (hG_of_sigma P hP)

theorem lemma44_ii_int_U (M : ℝ × ℝ → Sym3) (n : ℝ × ℝ → V3) (μ : ℝ × ℝ → ℝ) (U : ℝ)
    (hM : CS M) (hn : CV n)
    (hnn : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → nsq (n z) = 1)
    (heig : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → mv (M z) (n z) = smul (μ z) (n z))
    (hU : ∀ t u0 u1 : ℝ, |t| ≤ 1 → u0 ^ 2 + u1 ^ 2 = 1 → ∀ w : V3,
      nsq (mv (M (t * u0, t * u1)) (piU u0 u1 w)) ≤ U ^ 2 * nsq w) :
    rayMean (SsqF M) ≤ U ^ 2 * rayMean (DsqF n) := by
  rw [← rayMean_const_mul]
  refine rayMean_mono (SsqF_cont hM) (continuous_const.mul (DsqF_cont hn)) (fun θ t ht => ?_)
  have hz := ray_in_disc (θ := θ) ht
  have hu := Real.cos_sq_add_sin_sq θ
  exact lemma44_ii _ (Real.cos θ) (Real.sin θ) t hu _ _ U (hnn _ hz) (heig _ hz)
    (hU t _ _ ht hu)

theorem tp_Kc2_deg3 (P : Poly3) (hP : InP2 P) (i : ℕ) (hi : i ≤ 5) :
    TP 3 (fun θ => Kc P (Real.cos θ) (Real.sin θ) i) := by
  have C : ∀ k ≤ 2, TP 4 (fun θ => ck P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_ck P (by omega : k ≤ 3)).mono (by omega)
  have E : ∀ k ≤ 2, TP 4 (fun θ => ek P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_ek P (by omega : k ≤ 3)).mono (by omega)
  have c3 : ∀ u0 u1 : ℝ, ck P u0 u1 3 = 0 := fun u0 u1 => (dirS3_zero P hP u0 u1).2.2.1
  have e3 : ∀ u0 u1 : ℝ, ek P u0 u1 3 = 0 := fun u0 u1 => (dirS3_zero P hP u0 u1).2.2.2
  interval_cases i <;> simp only [Kc, c3, e3, mul_zero, sub_zero, zero_add] <;>
    repeat' (first
      | ((with_reducible refine C _ ?_); norm_num)
      | ((with_reducible refine E _ ?_); norm_num)
      | with_reducible exact (TP.const 0).mono (Nat.zero_le 4)
      | with_reducible apply TP.add
      | with_reducible apply TP.sub
      | with_reducible apply TP.neg
      | with_reducible apply TP.smul)

theorem tp_Gc_deg4 (P : Poly3) (i : ℕ) (hi : i ≤ 7) :
    TP 4 (fun θ => Gc P (Real.cos θ) (Real.sin θ) i) := by
  have A : ∀ k ≤ 3, TP 5 (fun θ => ak P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_ak P hk).mono (by omega)
  have B : ∀ k ≤ 3, TP 5 (fun θ => bk P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_bk P hk).mono (by omega)
  interval_cases i <;> simp only [Gc] <;>
    repeat' (first
      | ((with_reducible refine A _ ?_); norm_num)
      | ((with_reducible refine B _ ?_); norm_num)
      | with_reducible apply TP.add
      | with_reducible apply TP.sub
      | with_reducible apply TP.smul)

theorem T_classical_2q (q : ℕ) (a b : ℕ → ℝ) (θ₀ : ℝ) :
    trigPoly q a b θ₀ ^ 2
      ≤ (2 * (q : ℝ)) * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, trigPoly q a b θ ^ 2) :=
  (trigPoly_TP q a b).sq_le θ₀

theorem rayMean_eq_disc_2pi {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    rayMean (fun θ t => F (t * Real.cos θ, t * Real.sin θ))
      = (1 / (2 * π)) * ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, F z := by
  rw [rayMean_eq_radial hF, disc_eq_radial hF]

theorem rho2_eq_disc_2pi (P : Poly3) :
    rho2 P = (1 / (2 * π)) * ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, RZ P z := by
  have e : Rsq P = fun θ t => RZ P (t * Real.cos θ, t * Real.sin θ) := by
    funext θ t
    simp only [Rsq, RZ, mF_eq]
  unfold rho2
  rw [e]
  exact rayMean_eq_disc (cv_nsq (cv_Rv (cs_evalZ P) cv_mZ))

theorem rayMean_RsqF_eq_disc_2pi {M : ℝ × ℝ → Sym3} (hM : CS M) :
    rayMean (RsqF M)
      = (1 / (2 * π)) * ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, nsq (Rv (M z) (mZ z)) := by
  have e : RsqF M = fun θ t => nsq (Rv (M (t * Real.cos θ, t * Real.sin θ))
      (mZ (t * Real.cos θ, t * Real.sin θ))) := by
    funext θ t
    simp only [RsqF, mF_eq]
  rw [e]
  exact rayMean_eq_disc (F := fun z => nsq (Rv (M z) (mZ z))) (cv_nsq (cv_Rv hM cv_mZ))

theorem rayMean_DsqF_eq_disc_2pi {n : ℝ × ℝ → V3} (hn : CV n) :
    rayMean (DsqF n)
      = (1 / (2 * π)) * ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, nsq (vsub (n z) (mZ z)) := by
  have e : DsqF n = fun θ t => nsq (vsub (n (t * Real.cos θ, t * Real.sin θ))
      (mZ (t * Real.cos θ, t * Real.sin θ))) := by
    funext θ t
    simp only [DsqF, mF_eq]
  rw [e]
  exact rayMean_eq_disc (F := fun z => nsq (vsub (n z) (mZ z))) (cv_nsq (cv_vsub hn cv_mZ))

end ControlRouteAInt
