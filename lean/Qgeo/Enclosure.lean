import Qgeo.Integrals

/-!
# Soundness of the rational enclosures of `Qgeo/Checker.lean`

* `encNeg_sound`, `encPos_sound`: the partial sums with remainder bounds.
* `log_bridge`: `2g L(-g²) = log((1+g)/(1-g))` for `0 ≤ g < 1` (fundamental theorem of calculus).
* `atan_bridge`: `h L(h²) = arctan h` for `0 ≤ h`.
* `logEnc_sound`, `Menc_sound`, `atanEnc_sound`, `Lenc_sound`.
* `bisect_sound`: the bisection driver.
-/

noncomputable section

namespace Qgeo

open intervalIntegral Real

theorem encNeg_sound (τ : ℚ) (k N : ℕ) (h0 : 0 ≤ τ) (h1 : τ < 1) :
    ((encNeg τ k N).1 : ℝ) ≤ I k (-τ) ∧ I k (-τ) ≤ ((encNeg τ k N).2 : ℝ) := by
  have h0' : (0 : ℝ) ≤ τ := by exact_mod_cast h0
  have h1' : (τ : ℝ) < 1 := by exact_mod_cast h1
  have hs := I_ser (-τ) (t := -(τ : ℝ)) (by push_cast; ring) (by linarith) N k
  have lo := I_neg_ge (k + N) h0' h1'
  have hi := I_neg_le (k + N) h0' h1'
  have hp : 0 ≤ (τ : ℝ) ^ N := pow_nonneg h0' N
  have e : (2 * ((k + N : ℕ) : ℝ) + 1) = 2 * ((N : ℝ) + k) + 1 := by push_cast; ring
  rw [e] at lo hi
  simp only [encNeg]
  push_cast
  rw [hs, neg_neg]
  constructor
  · have := mul_le_mul_of_nonneg_left lo hp
    rw [div_eq_mul_one_div ((τ : ℝ) ^ N)]; linarith
  · have := mul_le_mul_of_nonneg_left hi hp
    rw [div_eq_mul_one_div ((τ : ℝ) ^ N)]; linarith

theorem encPos_sound (t : ℚ) (k N : ℕ) (h0 : 0 ≤ t) (hN : Even N) :
    ((encPos t k N).1 : ℝ) ≤ I k t ∧ I k t ≤ ((encPos t k N).2 : ℝ) := by
  have h0' : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have hs := I_ser t (t := (t : ℝ)) rfl (by linarith) N k
  have lo := I_nonneg (k + N) h0'
  have hi := I_le (k + N) h0'
  have hp : 0 ≤ (t : ℝ) ^ N := pow_nonneg h0' N
  have e : (2 * ((k + N : ℕ) : ℝ) + 1) = 2 * ((N : ℝ) + k) + 1 := by push_cast; ring
  rw [e] at hi
  simp only [encPos]
  push_cast
  rw [hs, hN.neg_pow]
  constructor
  · have := mul_nonneg hp lo; linarith
  · have := mul_le_mul_of_nonneg_left hi hp
    rw [div_eq_mul_one_div ((t : ℝ) ^ N)]; linarith

/-! ## The two transcendental bridges -/

theorem L_integrable {t : ℝ} (ht : -1 < t) :
    IntervalIntegrable (fun s : ℝ => 1 / (1 + t * s ^ 2)) MeasureTheory.volume 0 1 := by
  have h : ContinuousOn (fun s : ℝ => 1 / (1 + t * s ^ 2)) (Set.uIcc 0 1) :=
    ContinuousOn.div continuousOn_const
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
      (fun s hs => (one_add_pos ht hs).ne')
  exact h.intervalIntegrable

theorem log_bridge {g : ℝ} (h0 : 0 ≤ g) (h1 : g < 1) :
    2 * g * L (-g ^ 2) = Real.log ((1 + g) / (1 - g)) := by
  have hint := L_integrable (t := -g ^ 2) (by nlinarith)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s => Real.log (1 + g * s) - Real.log (1 - g * s))
      (2 * g * (1 / (1 + -g ^ 2 * x ^ 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hgx : g * x ≤ g := by nlinarith [hx.1, hx.2]
    have p1 : 0 < 1 + g * x := by nlinarith [hx.1]
    have p2 : 0 < 1 - g * x := by linarith
    have d1 := (((hasDerivAt_id x).const_mul g).const_add 1).log p1.ne'
    have d2 := (((hasDerivAt_id x).const_mul g).const_sub 1).log p2.ne'
    refine (d1.sub d2).congr_deriv ?_
    have p3 : (1 : ℝ) + -g ^ 2 * x ^ 2 = (1 + g * x) * (1 - g * x) := by ring
    simp only [id, mul_one]
    rw [p3]
    field_simp
    ring
  unfold L
  rw [← integral_const_mul, integral_eq_sub_of_hasDerivAt hd (hint.const_mul _)]
  simp only [mul_one, mul_zero, add_zero, sub_zero, Real.log_one]
  rw [Real.log_div (by linarith) (by linarith)]

theorem atan_bridge {h : ℝ} (h0 : 0 ≤ h) : h * L (h ^ 2) = arctan h := by
  have hint := L_integrable (t := h ^ 2) (by nlinarith)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s => arctan (h * s))
      (h * (1 / (1 + h ^ 2 * x ^ 2))) x := by
    intro x _
    refine ((hasDerivAt_id x).const_mul h).arctan.congr_deriv ?_
    simp only [id, mul_one]
    ring
  unfold L
  rw [← integral_const_mul, integral_eq_sub_of_hasDerivAt hd (hint.const_mul _)]
  simp

/-! ## `log` enclosure -/

theorem red_spec : ∀ (f : ℕ) (z : ℚ), 1 ≤ z →
    z = 2 ^ (red f z).1 * (red f z).2 ∧ 1 ≤ (red f z).2 := by
  intro f
  induction f with
  | zero => intro z hz; simp [red, hz]
  | succ f ih =>
    intro z hz
    simp only [red]
    split_ifs with h
    · obtain ⟨e, w⟩ := ih (z / 2) (by linarith)
      refine ⟨?_, w⟩
      rw [pow_succ, mul_comm _ (2 : ℚ), mul_assoc, ← e]
      ring
    · simp [hz]

theorem logEnc_sound (y : ℚ) (hy : 1 ≤ y) :
    ((logEnc y).1 : ℝ) ≤ Real.log y ∧ Real.log y ≤ ((logEnc y).2 : ℝ) := by
  have hdef : logEnc y =
      (((red 30 y).1 : ℚ) * (2 / 3 * (encNeg (1 / 9) 0 NL).1)
        + 2 * (((red 30 y).2 - 1) / ((red 30 y).2 + 1))
          * (encNeg ((((red 30 y).2 - 1) / ((red 30 y).2 + 1))
            * (((red 30 y).2 - 1) / ((red 30 y).2 + 1))) 0 NL).1,
       ((red 30 y).1 : ℚ) * (2 / 3 * (encNeg (1 / 9) 0 NL).2)
        + 2 * (((red 30 y).2 - 1) / ((red 30 y).2 + 1))
          * (encNeg ((((red 30 y).2 - 1) / ((red 30 y).2 + 1))
            * (((red 30 y).2 - 1) / ((red 30 y).2 + 1))) 0 NL).2) := rfl
  rw [hdef]
  obtain ⟨e, hw⟩ := red_spec 30 y hy
  set n := (red 30 y).1
  set w := (red 30 y).2
  set u : ℚ := (w - 1) / (w + 1) with hu
  clear_value u n w
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hu0 : 0 ≤ u := by rw [hu]; apply div_nonneg <;> linarith
  have hu1 : u < 1 := by rw [hu, div_lt_one (by linarith)]; linarith
  have hu0' : (0 : ℝ) ≤ u := by exact_mod_cast hu0
  have hu1' : (u : ℝ) < 1 := by exact_mod_cast hu1
  -- `log y = n log 2 + log w`
  have hyw : (y : ℝ) = 2 ^ n * (w : ℝ) := by exact_mod_cast e
  have hlog : Real.log y = n * Real.log 2 + Real.log w := by
    rw [hyw, Real.log_mul (by positivity) (by linarith), Real.log_pow]
  -- `log w = 2u L(-u²)` and `log 2 = (2/3) L(-1/9)`
  have hwu : ((1 + (u : ℝ)) / (1 - u)) = w := by
    rw [hu]; push_cast
    have : (w : ℝ) + 1 ≠ 0 := by linarith
    field_simp; ring
  have hlw := log_bridge hu0' hu1'
  rw [hwu] at hlw
  have hl2 := log_bridge (g := 1 / 3) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at hl2
  obtain ⟨a1, a2⟩ := encNeg_sound (1 / 9) 0 NL (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := encNeg_sound (u * u) 0 NL (by positivity) (by nlinarith)
  rw [← L_eq_I] at a1 a2 b1 b2
  have c1 : (((1 / 9 : ℚ)) : ℝ) = (1 / 3 : ℝ) ^ 2 := by norm_num
  have c2 : (((u * u : ℚ)) : ℝ) = (u : ℝ) ^ 2 := by push_cast; ring
  rw [c1] at a1 a2
  rw [c2] at b1 b2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  rw [hlog, ← hlw, ← hl2]
  constructor
  · have := mul_le_mul_of_nonneg_left a1 hn
    have := mul_le_mul_of_nonneg_left b1 (by positivity : (0 : ℝ) ≤ 2 * u)
    nlinarith
  · have := mul_le_mul_of_nonneg_left a2 hn
    have := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ 2 * u)
    nlinarith

theorem l3OfL_cast (τ ℓ : ℚ) :
    ((l3OfL τ ℓ : ℚ) : ℝ) = ((ℓ : ℝ) - 1 - τ / 3 - (τ : ℝ) ^ 2 / 5) / (τ : ℝ) ^ 3 := by
  simp only [l3OfL]; push_cast; ring

theorem Menc_sound (g : ℚ) (h0 : 0 ≤ g) (h1 : g < 1) :
    ((Menc g).1 : ℝ) ≤ L3 (-(g : ℝ) ^ 2) ∧ L3 (-(g : ℝ) ^ 2) ≤ ((Menc g).2 : ℝ) := by
  have h0' : (0 : ℝ) ≤ g := by exact_mod_cast h0
  have h1' : (g : ℝ) < 1 := by exact_mod_cast h1
  unfold Menc
  split_ifs with hg
  · have := encNeg_sound (g * g) 3 N3 (by positivity) (by nlinarith)
    rw [← L3_eq_I] at this
    have c : (((g * g : ℚ)) : ℝ) = (g : ℝ) ^ 2 := by push_cast; ring
    rw [c] at this
    exact this
  · have hg' : (1 / 2 : ℝ) ≤ g := by
      have : (1 / 2 : ℚ) ≤ g := le_of_not_gt hg
      have h2 : (1 : ℚ) ≤ 2 * g := by linarith
      have h3 : (1 : ℝ) ≤ 2 * g := by exact_mod_cast h2
      linarith
    have hy : (1 : ℚ) ≤ (1 + g) / (1 - g) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    obtain ⟨e1, e2⟩ := logEnc_sound _ hy
    have c : (((1 + g) / (1 - g) : ℚ) : ℝ) = (1 + (g : ℝ)) / (1 - g) := by push_cast; ring
    rw [c, ← log_bridge h0' h1'] at e1 e2
    have hLeq := L_eq (t := -(g : ℝ) ^ 2) (by nlinarith)
    unfold Lpoly at hLeq
    have hτ : (0 : ℝ) < ((g * g : ℚ) : ℝ) ^ 3 := by push_cast; positivity
    have cg : (((g * g : ℚ)) : ℝ) = (g : ℝ) ^ 2 := by push_cast; ring
    have key : L3 (-(g : ℝ) ^ 2) = (L (-(g : ℝ) ^ 2) - 1 - ((g * g : ℚ) : ℝ) / 3
        - ((g * g : ℚ) : ℝ) ^ 2 / 5) / ((g * g : ℚ) : ℝ) ^ 3 := by
      rw [eq_div_iff hτ.ne', cg, hLeq]; ring
    have hg2 : (0 : ℝ) < 2 * g := by linarith
    rw [l3OfL_cast, l3OfL_cast, key]
    push_cast
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      have : ((logEnc ((1 + g) / (1 - g))).1 : ℝ) / (2 * g) ≤ L (-(g : ℝ) ^ 2) := by
        rw [div_le_iff₀ hg2]; linarith
      linarith
    · apply div_le_div_of_nonneg_right _ (by positivity)
      have : L (-(g : ℝ) ^ 2) ≤ ((logEnc ((1 + g) / (1 - g))).2 : ℝ) / (2 * g) := by
        rw [le_div_iff₀ hg2]; linarith
      linarith

/-! ## `arctan` enclosure -/

theorem piLo_lt : (piLo : ℝ) < π := by
  have := pi_gt_d20
  have e : (piLo : ℝ) = 3.14159265358979323846 := by norm_num [piLo]
  rw [e]; exact this

theorem lt_piHi : π < (piHi : ℝ) := by
  have := pi_lt_d20
  have e : (piHi : ℝ) = 3.14159265358979323847 := by norm_num [piHi]
  rw [e]; exact this

theorem atanSmall_sound (x : ℚ) (h0 : 0 ≤ x) :
    ((atanSmall x).1 : ℝ) ≤ arctan x ∧ arctan x ≤ ((atanSmall x).2 : ℝ) := by
  have h0' : (0 : ℝ) ≤ x := by exact_mod_cast h0
  obtain ⟨e1, e2⟩ := encPos_sound (x * x) 0 NA (by positivity) (by decide)
  rw [← L_eq_I] at e1 e2
  have c : (((x * x : ℚ)) : ℝ) = (x : ℝ) ^ 2 := by push_cast; ring
  rw [c] at e1 e2
  rw [← atan_bridge h0']
  simp only [atanSmall]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left e1 h0', mul_le_mul_of_nonneg_left e2 h0'⟩

theorem atanEnc_sound (h : ℚ) (h1 : 1 ≤ h) :
    ((atanEnc h).1 : ℝ) ≤ arctan h ∧ arctan h ≤ ((atanEnc h).2 : ℝ) := by
  have h1' : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have p1 := piLo_lt
  have p2 := lt_piHi
  unfold atanEnc
  split_ifs with h2
  · have hx : (0 : ℚ) ≤ (h - 1) / (h + 1) := div_nonneg (by linarith) (by linarith)
    obtain ⟨e1, e2⟩ := atanSmall_sound _ hx
    have c : ((((h - 1) / (h + 1) : ℚ)) : ℝ) = ((h : ℝ) - 1) / (h + 1) := by push_cast; ring
    rw [c] at e1 e2
    have hlt : (1 : ℝ) * (((h : ℝ) - 1) / (h + 1)) < 1 := by
      rw [one_mul, div_lt_one (by linarith)]; linarith
    have hadd := arctan_add hlt
    rw [arctan_one] at hadd
    have : (1 + ((h : ℝ) - 1) / (h + 1)) / (1 - 1 * (((h : ℝ) - 1) / (h + 1))) = h := by
      have : (h : ℝ) + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [this] at hadd
    push_cast
    constructor <;> linarith
  · have hpos : (0 : ℝ) < h := by linarith
    obtain ⟨e1, e2⟩ := atanSmall_sound (1 / h) (by positivity)
    have c : (((1 / h : ℚ)) : ℝ) = (h : ℝ)⁻¹ := by push_cast; ring
    rw [c, arctan_inv_of_pos hpos] at e1 e2
    push_cast
    constructor <;> linarith

theorem Lenc_sound (h : ℚ) (h1 : 1 ≤ h) :
    ((Lenc h).1 : ℝ) ≤ L ((h : ℝ) ^ 2) ∧ L ((h : ℝ) ^ 2) ≤ ((Lenc h).2 : ℝ) := by
  have hpos : (0 : ℝ) < h := by
    have : (0 : ℚ) < h := by linarith
    exact_mod_cast this
  obtain ⟨e1, e2⟩ := atanEnc_sound h h1
  have key : L ((h : ℝ) ^ 2) = arctan h / h := by
    rw [eq_div_iff hpos.ne', mul_comm, atan_bridge hpos.le]
  simp only [Lenc]
  push_cast
  rw [key]
  exact ⟨div_le_div_of_nonneg_right e1 hpos.le, div_le_div_of_nonneg_right e2 hpos.le⟩

/-! ## The bisection driver -/

theorem bisect_sound (ok : ℚ → ℚ → Bool) (f : ℚ → ℝ) (P : ℝ → Prop)
    (hok : ∀ a b, ok a b = true → ∀ x, f a ≤ x → x ≤ f b → P x) :
    ∀ n a b, bisect ok n a b = true → ∀ x, f a ≤ x → x ≤ f b → P x := by
  intro n
  induction n with
  | zero => intro a b h; exact hok a b h
  | succ n ih =>
    intro a b h x hx1 hx2
    simp only [bisect, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact hok a b h x hx1 hx2
    · rcases le_total x (f ((a + b) / 2)) with hm | hm
      · exact ih a _ h1 x hx1 hm
      · exact ih _ b h2 x hm hx2

end Qgeo
