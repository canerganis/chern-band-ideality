import Qgeo.Dz

/-!
# The density is bounded; `J(A, b)` is a genuine integral

With `a = 1 - X`, `c = 1 - Y` (`X = cos k_x`, `Y = cos k_y`, so `a, c ∈ [0, 2]`):
* `Re N = -(b/2)(a - c)² + A a c (b(a+c)/2 - 1)`;
* `G = (Re N)² + a(2-a) c(2-c) ((a-c)(1-A-b)/2)²`;
* `p_A = a + c - ac + A ac ≥ min(A, 1) (a + c)`.

Hence `|G| ≤ K (a+c)⁴` and `G/p⁴ ≤ K/min(A,1)⁴`. The same formulas, with `A` complex, are used
for the holomorphy in `A` (`Qgeo/Holo.lean`).
-/

noncomputable section

namespace Qgeo

open Real MeasureTheory

theorem reNf_ac (A b X Y : ℝ) :
    reNf A b X Y = -(b / 2) * ((1 - X) - (1 - Y)) ^ 2
      + A * ((1 - X) * (1 - Y)) * (b * ((1 - X) + (1 - Y)) / 2 - 1) := by
  unfold reNf pXY; ring

theorem Gf_ac (A b X Y : ℝ) :
    Gf A b X Y = reNf A b X Y ^ 2
      + (1 - X) * (2 - (1 - X)) * ((1 - Y) * (2 - (1 - Y)))
        * (((1 - X) - (1 - Y)) * (1 - A - b) / 2) ^ 2 := by
  unfold Gf; ring

theorem pXY_ac (A X Y : ℝ) :
    pXY A X Y = (1 - X) + (1 - Y) - (1 - X) * (1 - Y) + A * ((1 - X) * (1 - Y)) := by
  unfold pXY; ring

/-- `ac ≤ a + c` and `ac ≤ (a+c)²/4` for `a, c ∈ [0, 2]`. -/
theorem ac_le {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    a * c ≤ a + c ∧ a * c ≤ (a + c) ^ 2 / 4 := by
  constructor <;> nlinarith [sq_nonneg (a - c)]

/-- Lower bound for `p_A`, real `A > 0`. -/
theorem pXY_ge {A X Y : ℝ} (hA : 0 < A) (hX : -1 ≤ X) (hX1 : X ≤ 1) (hY : -1 ≤ Y) (hY1 : Y ≤ 1) :
    min A 1 * ((1 - X) + (1 - Y)) ≤ pXY A X Y := by
  rw [pXY_ac]
  obtain ⟨h1, -⟩ := ac_le (a := 1 - X) (c := 1 - Y) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hac : 0 ≤ (1 - X) * (1 - Y) := mul_nonneg (by linarith) (by linarith)
  rcases le_total A 1 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- Upper bound for `|G|` in the variables `a, c ∈ [0, 2]`. -/
theorem Gac_le (A b a c : ℝ) (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    |(-(b / 2) * (a - c) ^ 2 + A * (a * c) * (b * (a + c) / 2 - 1)) ^ 2
      + a * (2 - a) * (c * (2 - c)) * ((a - c) * (1 - A - b) / 2) ^ 2|
      ≤ ((|b| / 2 + |A| * (2 * |b| + 1) / 4) ^ 2 + (1 - A - b) ^ 2 / 4) * (a + c) ^ 4 := by
  obtain ⟨-, hac4⟩ := ac_le ha0 ha2 hc0 hc2
  have hs0 : 0 ≤ a + c := by linarith
  have hacn : 0 ≤ a * c := mul_nonneg ha0 hc0
  have hsq : (a - c) ^ 2 ≤ (a + c) ^ 2 := by nlinarith
  set B := |b| / 2 + |A| * (2 * |b| + 1) / 4
  have hR : |-(b / 2) * (a - c) ^ 2 + A * (a * c) * (b * (a + c) / 2 - 1)| ≤ B * (a + c) ^ 2 := by
    have t1 : |-(b / 2) * (a - c) ^ 2| ≤ |b| / 2 * (a + c) ^ 2 := by
      rw [abs_mul, abs_neg, abs_div, abs_two, abs_of_nonneg (sq_nonneg (a - c))]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hx : |b * (a + c) / 2| ≤ 2 * |b| := by
      rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_two]
      have : a + c ≤ 4 := by linarith
      nlinarith [abs_nonneg b]
    have e : |b * (a + c) / 2 - 1| ≤ 2 * |b| + 1 := by
      have := abs_le.mp hx
      rw [abs_le]; constructor <;> linarith
    have t2 : |A * (a * c) * (b * (a + c) / 2 - 1)| ≤ |A| * (2 * |b| + 1) / 4 * (a + c) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hacn]
      calc |A| * (a * c) * |b * (a + c) / 2 - 1| ≤ |A| * ((a + c) ^ 2 / 4) * (2 * |b| + 1) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hac4 (abs_nonneg A)) e (abs_nonneg _)
            positivity
        _ = |A| * (2 * |b| + 1) / 4 * (a + c) ^ 2 := by ring
    calc _ ≤ |-(b / 2) * (a - c) ^ 2| + |A * (a * c) * (b * (a + c) / 2 - 1)| := abs_add_le _ _
      _ ≤ |b| / 2 * (a + c) ^ 2 + |A| * (2 * |b| + 1) / 4 * (a + c) ^ 2 := add_le_add t1 t2
      _ = B * (a + c) ^ 2 := by simp only [B]; ring
  have h2a : 0 ≤ a * (2 - a) := mul_nonneg ha0 (by linarith)
  have h2c : 0 ≤ c * (2 - c) := mul_nonneg hc0 (by linarith)
  have hI2 : a * (2 - a) * (c * (2 - c)) * ((a - c) * (1 - A - b) / 2) ^ 2
      ≤ (1 - A - b) ^ 2 / 4 * (a + c) ^ 4 := by
    have h1 : a * (2 - a) * (c * (2 - c)) ≤ (a + c) ^ 2 := by
      have : a * (2 - a) * (c * (2 - c)) ≤ 4 * (a * c) := by
        have e : 4 * (a * c) - a * (2 - a) * (c * (2 - c)) = a * c * (2 * a + 2 * c - a * c) := by
          ring
        have : 0 ≤ a * c * (2 * a + 2 * c - a * c) := by
          apply mul_nonneg hacn; nlinarith
        linarith
      linarith
    have e : ((a - c) * (1 - A - b) / 2) ^ 2 = (a - c) ^ 2 * ((1 - A - b) ^ 2 / 4) := by ring
    rw [e]
    calc a * (2 - a) * (c * (2 - c)) * ((a - c) ^ 2 * ((1 - A - b) ^ 2 / 4))
        ≤ (a + c) ^ 2 * ((a + c) ^ 2 * ((1 - A - b) ^ 2 / 4)) := by
          apply mul_le_mul h1 _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (1 - A - b) ^ 2 / 4 * (a + c) ^ 4 := by ring
  have hI : 0 ≤ a * (2 - a) * (c * (2 - c)) * ((a - c) * (1 - A - b) / 2) ^ 2 := by positivity
  rw [abs_of_nonneg (by positivity)]
  have hR2 : (-(b / 2) * (a - c) ^ 2 + A * (a * c) * (b * (a + c) / 2 - 1)) ^ 2
      ≤ (B * (a + c) ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
  calc _ ≤ (B * (a + c) ^ 2) ^ 2 + (1 - A - b) ^ 2 / 4 * (a + c) ^ 4 := add_le_add hR2 hI2
    _ = (B ^ 2 + (1 - A - b) ^ 2 / 4) * (a + c) ^ 4 := by ring

theorem Gf_le {A b X Y : ℝ} (hX : -1 ≤ X) (hX1 : X ≤ 1) (hY : -1 ≤ Y) (hY1 : Y ≤ 1) :
    |Gf A b X Y| ≤ ((|b| / 2 + |A| * (2 * |b| + 1) / 4) ^ 2 + (1 - A - b) ^ 2 / 4)
      * ((1 - X) + (1 - Y)) ^ 4 := by
  rw [Gf_ac, reNf_ac]
  exact Gac_le A b (1 - X) (1 - Y) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The density `G/p⁴` is bounded on `ℝ²`, real `A > 0` (it is `0` where `p = 0`). -/
theorem dens_bound {A : ℝ} (hA : 0 < A) (b : ℝ) :
    ∀ x y : ℝ, |Gf A b (cos x) (cos y) / pXY A (cos x) (cos y) ^ 4|
      ≤ ((|b| / 2 + |A| * (2 * |b| + 1) / 4) ^ 2 + (1 - A - b) ^ 2 / 4) / min A 1 ^ 4 := by
  intro x y
  have hX := neg_one_le_cos x
  have hX1 := cos_le_one x
  have hY := neg_one_le_cos y
  have hY1 := cos_le_one y
  have hm : 0 < min A 1 := lt_min hA one_pos
  have hK : 0 ≤ (|b| / 2 + |A| * (2 * |b| + 1) / 4) ^ 2 + (1 - A - b) ^ 2 / 4 := by positivity
  have hs : 0 ≤ (1 - cos x) + (1 - cos y) := by linarith
  have hp := pXY_ge hA hX hX1 hY hY1
  have hG := Gf_le (A := A) (b := b) hX hX1 hY hY1
  rcases eq_or_lt_of_le hs with h0 | hpos
  · rw [← h0] at hG
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hG
    have : Gf A b (cos x) (cos y) = 0 := abs_nonpos_iff.mp hG
    rw [this, zero_div, abs_zero]
    positivity
  · have hp0 : 0 < pXY A (cos x) (cos y) := lt_of_lt_of_le (by positivity) hp
    rw [abs_div, abs_of_pos (pow_pos hp0 4), div_le_div_iff₀ (pow_pos hp0 4) (pow_pos hm 4)]
    have h2 : (min A 1 * ((1 - cos x) + (1 - cos y))) ^ 4 ≤ pXY A (cos x) (cos y) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hp 4
    calc |Gf A b (cos x) (cos y)| * min A 1 ^ 4
        ≤ ((|b| / 2 + |A| * (2 * |b| + 1) / 4) ^ 2 + (1 - A - b) ^ 2 / 4)
          * ((1 - cos x) + (1 - cos y)) ^ 4 * min A 1 ^ 4 :=
          mul_le_mul_of_nonneg_right hG (by positivity)
      _ = ((|b| / 2 + |A| * (2 * |b| + 1) / 4) ^ 2 + (1 - A - b) ^ 2 / 4)
          * (min A 1 * ((1 - cos x) + (1 - cos y))) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hK

/-! ## Measure theory: `J(A, b) = ∫ G/p⁴` and integrability -/

/-- The density formula `G(cos x, cos y)/p⁴` as a function on `ℝ²`. -/
def Fr (A b : ℝ) (k : ℝ × ℝ) : ℝ := Gf A b (cos k.1) (cos k.2) / pXY A (cos k.1) (cos k.2) ^ 4

theorem Gf_cont (A b : ℝ) : Continuous fun k : ℝ × ℝ => Gf A b (cos k.1) (cos k.2) := by
  unfold Gf reNf pXY; fun_prop

theorem pXY_cont (A : ℝ) : Continuous fun k : ℝ × ℝ => pXY A (cos k.1) (cos k.2) := by
  unfold pXY; fun_prop

theorem Fr_measurable (A b : ℝ) : Measurable (Fr A b) :=
  (Gf_cont A b).measurable.div ((pXY_cont A).measurable.pow_const 4)

theorem square_measurable : MeasurableSet square :=
  measurableSet_Icc.prod measurableSet_Icc

theorem square_finite : volume square < ⊤ := by
  unfold square
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc, ENNReal.mul_lt_top]

theorem Fr_integrableOn {A : ℝ} (hA : 0 < A) (b : ℝ) : IntegrableOn (Fr A b) square := by
  refine IntegrableOn.of_bound square_finite (Fr_measurable A b).aestronglyMeasurable
    (((|b| / 2 + |A| * (2 * |b| + 1) / 4) ^ 2 + (1 - A - b) ^ 2 / 4) / min A 1 ^ 4) ?_
  exact Filter.Eventually.of_forall fun k => by
    rw [Real.norm_eq_abs]; exact dens_bound hA b k.1 k.2

/-- `{k : cos k₁ = 1}` is a null set of `ℝ²`. -/
theorem null_cos_one : volume {k : ℝ × ℝ | cos k.1 = 1} = 0 := by
  have hZ : ({x : ℝ | cos x = 1} : Set ℝ).Countable := by
    have : {x : ℝ | cos x = 1} ⊆ Set.range (fun n : ℤ => (n : ℝ) * (2 * π)) := by
      intro x hx
      obtain ⟨n, hn⟩ := (cos_eq_one_iff x).mp hx
      exact ⟨n, hn⟩
    exact (Set.countable_range _).mono this
  have e : {k : ℝ × ℝ | cos k.1 = 1} = {x : ℝ | cos x = 1} ×ˢ Set.univ := by
    ext k; simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, hZ.measure_zero, zero_mul]

theorem pA_ne_zero {A : ℝ} (hA : 0 < A) {x y : ℝ} (h : cos x ≠ 1) : pA A x y ≠ 0 := by
  rw [pA_eq]
  have hX1 := cos_le_one x
  have hlt : cos x < 1 := lt_of_le_of_ne hX1 h
  have hp := pXY_ge hA (neg_one_le_cos x) hX1 (neg_one_le_cos y) (cos_le_one y)
  have hm : 0 < min A 1 := lt_min hA one_pos
  have : 0 < min A 1 * ((1 - cos x) + (1 - cos y)) := by
    apply mul_pos hm; linarith [cos_le_one y]
  linarith

/-- `|∂_z(q/p)|² = G/p⁴` almost everywhere. -/
theorem Jdens_ae {A : ℝ} (hA : 0 < A) (b : ℝ) :
    ∀ᵐ k : ℝ × ℝ, Jdens A b k.1 k.2 = Fr A b k := by
  have : ∀ᵐ k : ℝ × ℝ, k ∉ {k : ℝ × ℝ | cos k.1 = 1} :=
    measure_eq_zero_iff_ae_notMem.mp null_cos_one
  filter_upwards [this] with k hk
  rw [Jdens_eq A b k.1 k.2 (pA_ne_zero hA hk)]
  rfl

/-- `J(A, b)` is a genuine (Lebesgue) integral for `A > 0`. -/
theorem J_integrable' {A : ℝ} (hA : 0 < A) (b : ℝ) :
    IntegrableOn (fun k : ℝ × ℝ => Jdens A b k.1 k.2) square :=
  (Fr_integrableOn hA b).congr_fun_ae (ae_restrict_of_ae ((Jdens_ae hA b).mono fun k h => h.symm))

theorem Jint_eq_Fr {A : ℝ} (hA : 0 < A) (b : ℝ) : Jint A b = ∫ k in square, Fr A b k := by
  unfold Jint
  exact setIntegral_congr_ae square_measurable ((Jdens_ae hA b).mono fun k h _ => h)

end Qgeo
