import Qgeo.Stage1
import Qgeo.Equality

/-!
# Stage 2: `A ↦ J(A, b)` is holomorphic on `Re A > 0`

With `a = 1 - cos k_x`, `c = 1 - cos k_y` the density is
`F(A) = ((r₀ + Aρ)² + w (1 - A - b)²)/(p₀ + A ac)⁴`, with `r₀ = -(b/2)(a-c)²`,
`ρ = ac(b(a+c)/2 - 1)`, `w = a(2-a)c(2-c)(a-c)²/4`, `p₀ = a + c - ac`; this is item 3 of the proof of
the extension of Lemma `appK:closed` in app_kappa1.tex. For complex `A` with `Re A ≥ m > 0` and
`‖A‖ ≤ R`: `‖p₀ + A ac‖ ≥ min(m,1)(a+c)` and the numerator and its `A`-derivative are
`O((a+c)⁴)`, so `F` and `∂_A F` are bounded, and the integral is holomorphic by differentiation
under the integral sign.
-/

noncomputable section

namespace Qgeo

open Real MeasureTheory Filter Topology

def r0f (b a c : ℝ) : ℝ := -(b / 2) * (a - c) ^ 2
def rhof (b a c : ℝ) : ℝ := a * c * (b * (a + c) / 2 - 1)
def wf (a c : ℝ) : ℝ := a * (2 - a) * (c * (2 - c)) * (a - c) ^ 2 / 4
def p0f (a c : ℝ) : ℝ := a + c - a * c

/-- Numerator, holomorphic in `A`. -/
def Gc (A : ℂ) (b a c : ℝ) : ℂ :=
  ((r0f b a c : ℂ) + A * (rhof b a c : ℂ)) ^ 2 + (wf a c : ℂ) * (1 - A - (b : ℂ)) ^ 2

/-- Its `A`-derivative. -/
def Gc' (A : ℂ) (b a c : ℝ) : ℂ :=
  2 * ((r0f b a c : ℂ) + A * (rhof b a c : ℂ)) * (rhof b a c : ℂ)
    - 2 * (wf a c : ℂ) * (1 - A - (b : ℂ))

/-- Denominator `p_A`. -/
def Pc (A : ℂ) (a c : ℝ) : ℂ := (p0f a c : ℂ) + A * ((a * c : ℝ) : ℂ)

def Fc (A : ℂ) (b : ℝ) (k : ℝ × ℝ) : ℂ :=
  Gc A b (1 - cos k.1) (1 - cos k.2) / Pc A (1 - cos k.1) (1 - cos k.2) ^ 4

def Fc' (A : ℂ) (b : ℝ) (k : ℝ × ℝ) : ℂ :=
  Gc' A b (1 - cos k.1) (1 - cos k.2) / Pc A (1 - cos k.1) (1 - cos k.2) ^ 4
    - 4 * Gc A b (1 - cos k.1) (1 - cos k.2) * (((1 - cos k.1) * (1 - cos k.2) : ℝ) : ℂ)
      / Pc A (1 - cos k.1) (1 - cos k.2) ^ 5

/-- `J(A, b)` for complex `A`. -/
def Jc (A : ℂ) (b : ℝ) : ℂ := ∫ k in square, Fc A b k

/-! ## Real `A` -/

theorem Fc_real (A b : ℝ) (k : ℝ × ℝ) : Fc (A : ℂ) b k = (Fr A b k : ℂ) := by
  unfold Fc Fr Gc Pc
  rw [Gf_ac, reNf_ac, pXY_ac]
  unfold r0f rhof wf p0f
  push_cast
  ring

theorem Jc_real {A : ℝ} (hA : 0 < A) (b : ℝ) : Jc (A : ℂ) b = (Jint A b : ℂ) := by
  unfold Jc
  simp_rw [Fc_real]
  rw [integral_complex_ofReal, Jint_eq_Fr hA]

/-! ## Bounds -/

theorem r0_le (b : ℝ) {a c : ℝ} (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) :
    |r0f b a c| ≤ |b| / 2 * (a + c) ^ 2 := by
  unfold r0f
  rw [abs_mul, abs_neg, abs_div, abs_two, abs_of_nonneg (sq_nonneg (a - c))]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem rho_le (b : ℝ) {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    |rhof b a c| ≤ (2 * |b| + 1) / 4 * (a + c) ^ 2 := by
  unfold rhof
  obtain ⟨-, hac4⟩ := ac_le ha0 ha2 hc0 hc2
  have hs0 : 0 ≤ a + c := by linarith
  have hx : |b * (a + c) / 2| ≤ 2 * |b| := by
    rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_two]
    have : a + c ≤ 4 := by linarith
    nlinarith [abs_nonneg b]
  have e : |b * (a + c) / 2 - 1| ≤ 2 * |b| + 1 := by
    have := abs_le.mp hx
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_nonneg (mul_nonneg ha0 hc0)]
  calc a * c * |b * (a + c) / 2 - 1| ≤ (a + c) ^ 2 / 4 * (2 * |b| + 1) :=
        mul_le_mul hac4 e (abs_nonneg _) (by positivity)
    _ = (2 * |b| + 1) / 4 * (a + c) ^ 2 := by ring

theorem w_le {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ wf a c ∧ wf a c ≤ (a + c) ^ 4 / 4 := by
  unfold wf
  have h2a : 0 ≤ a * (2 - a) := mul_nonneg ha0 (by linarith)
  have h2c : 0 ≤ c * (2 - c) := mul_nonneg hc0 (by linarith)
  have hacn : 0 ≤ a * c := mul_nonneg ha0 hc0
  obtain ⟨-, hac4⟩ := ac_le ha0 ha2 hc0 hc2
  refine ⟨by positivity, ?_⟩
  have h1 : a * (2 - a) * (c * (2 - c)) ≤ (a + c) ^ 2 := by
    have e : 4 * (a * c) - a * (2 - a) * (c * (2 - c)) = a * c * (2 * a + 2 * c - a * c) := by ring
    have : 0 ≤ a * c * (2 * a + 2 * c - a * c) := by apply mul_nonneg hacn; nlinarith
    linarith
  have hsq : (a - c) ^ 2 ≤ (a + c) ^ 2 := by nlinarith
  have := mul_le_mul h1 hsq (sq_nonneg _) (sq_nonneg _)
  nlinarith

theorem Pc_ge {A : ℂ} {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hA : m ≤ A.re) {a c : ℝ}
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    m * (a + c) ≤ ‖Pc A a c‖ := by
  obtain ⟨h1, -⟩ := ac_le ha0 ha2 hc0 hc2
  have hacn : 0 ≤ a * c := mul_nonneg ha0 hc0
  have hre : (Pc A a c).re = a + c - a * c + A.re * (a * c) := by
    unfold Pc p0f; simp [Complex.add_re, Complex.mul_re]
  calc m * (a + c) ≤ a + c - a * c + A.re * (a * c) := by nlinarith
    _ = (Pc A a c).re := hre.symm
    _ ≤ ‖Pc A a c‖ := Complex.re_le_norm _

theorem lin_le (A : ℂ) (b : ℝ) {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    ‖(r0f b a c : ℂ) + A * (rhof b a c : ℂ)‖
      ≤ (|b| / 2 + ‖A‖ * ((2 * |b| + 1) / 4)) * (a + c) ^ 2 := by
  have h1 := r0_le b ha0 hc0
  have h2 := rho_le b ha0 ha2 hc0 hc2
  calc ‖(r0f b a c : ℂ) + A * (rhof b a c : ℂ)‖ ≤ ‖(r0f b a c : ℂ)‖ + ‖A‖ * ‖(rhof b a c : ℂ)‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ = |r0f b a c| + ‖A‖ * |rhof b a c| := by rw [Complex.norm_real, Complex.norm_real]; rfl
    _ ≤ |b| / 2 * (a + c) ^ 2 + ‖A‖ * ((2 * |b| + 1) / 4 * (a + c) ^ 2) := by
        gcongr
    _ = _ := by ring

theorem oneAb_le (A : ℂ) (b : ℝ) : ‖1 - A - (b : ℂ)‖ ≤ 1 + ‖A‖ + |b| := by
  calc ‖1 - A - (b : ℂ)‖ ≤ ‖1 - A‖ + ‖(b : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖(1 : ℂ)‖ + ‖A‖ + ‖(b : ℂ)‖ := by gcongr; exact norm_sub_le _ _
    _ = 1 + ‖A‖ + |b| := by rw [norm_one, Complex.norm_real]; rfl

/-- Constants. -/
def KB (A : ℂ) (b : ℝ) : ℝ := |b| / 2 + ‖A‖ * ((2 * |b| + 1) / 4)
def K2 (A : ℂ) (b : ℝ) : ℝ := KB A b ^ 2 + (1 + ‖A‖ + |b|) ^ 2 / 4
def K1 (A : ℂ) (b : ℝ) : ℝ := 2 * KB A b * ((2 * |b| + 1) / 4) + (1 + ‖A‖ + |b|) / 2

theorem Gc_le (A : ℂ) (b : ℝ) {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    ‖Gc A b a c‖ ≤ K2 A b * (a + c) ^ 4 := by
  have hL := lin_le A b ha0 ha2 hc0 hc2
  obtain ⟨hw0, hw⟩ := w_le ha0 ha2 hc0 hc2
  have hO := oneAb_le A b
  have hKB : 0 ≤ KB A b := by unfold KB; positivity
  unfold Gc K2
  calc _ ≤ ‖((r0f b a c : ℂ) + A * (rhof b a c : ℂ)) ^ 2‖ + ‖(wf a c : ℂ) * (1 - A - (b : ℂ)) ^ 2‖ :=
        norm_add_le _ _
    _ = ‖(r0f b a c : ℂ) + A * (rhof b a c : ℂ)‖ ^ 2 + wf a c * ‖1 - A - (b : ℂ)‖ ^ 2 := by
        rw [norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
    _ ≤ (KB A b * (a + c) ^ 2) ^ 2 + (a + c) ^ 4 / 4 * (1 + ‖A‖ + |b|) ^ 2 := by
        gcongr
        · exact hL
    _ = _ := by ring

theorem Gc'_le (A : ℂ) (b : ℝ) {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    ‖Gc' A b a c‖ ≤ K1 A b * (a + c) ^ 4 := by
  have hL := lin_le A b ha0 ha2 hc0 hc2
  have hr := rho_le b ha0 ha2 hc0 hc2
  obtain ⟨hw0, hw⟩ := w_le ha0 ha2 hc0 hc2
  have hO := oneAb_le A b
  unfold Gc' K1
  calc _ ≤ ‖2 * ((r0f b a c : ℂ) + A * (rhof b a c : ℂ)) * (rhof b a c : ℂ)‖
        + ‖2 * (wf a c : ℂ) * (1 - A - (b : ℂ))‖ := norm_sub_le _ _
    _ = 2 * ‖(r0f b a c : ℂ) + A * (rhof b a c : ℂ)‖ * |rhof b a c|
        + 2 * wf a c * ‖1 - A - (b : ℂ)‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw0]
        norm_num
    _ ≤ 2 * (KB A b * (a + c) ^ 2) * ((2 * |b| + 1) / 4 * (a + c) ^ 2)
        + 2 * ((a + c) ^ 4 / 4) * (1 + ‖A‖ + |b|) := by
        have hKB : 0 ≤ KB A b := by unfold KB; positivity
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left (by unfold KB; exact hL) (by norm_num)) hr
            (abs_nonneg _) (by positivity)
        · exact mul_le_mul (by linarith) hO (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Degenerate point `a = c = 0`. -/
theorem Gc_zero (A : ℂ) (b : ℝ) : Gc A b 0 0 = 0 := by
  simp [Gc, r0f, rhof, wf]

theorem Pc_zero (A : ℂ) : Pc A 0 0 = 0 := by
  simp [Pc, p0f]

theorem frac_le {N P : ℂ} {K m s : ℝ} (n : ℕ) (hm : 0 < m) (hs : 0 < s) (hN : ‖N‖ ≤ K * s ^ n)
    (hP : m * s ≤ ‖P‖) : ‖N / P ^ n‖ ≤ K / m ^ n := by
  have hP0 : 0 < ‖P‖ := lt_of_lt_of_le (by positivity) hP
  have hK : 0 ≤ K := by
    have := (norm_nonneg N).trans hN
    exact nonneg_of_mul_nonneg_left this (by positivity)
  rw [norm_div, norm_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖N‖ * m ^ n ≤ K * s ^ n * m ^ n := by gcongr
    _ = K * (m * s) ^ n := by ring
    _ ≤ K * ‖P‖ ^ n := by gcongr

/-! ## Pointwise bounds and derivative -/

def KBr (R b : ℝ) : ℝ := |b| / 2 + R * ((2 * |b| + 1) / 4)
def K2r (R b : ℝ) : ℝ := KBr R b ^ 2 + (1 + R + |b|) ^ 2 / 4
def K1r (R b : ℝ) : ℝ := 2 * KBr R b * ((2 * |b| + 1) / 4) + (1 + R + |b|) / 2

theorem K2_le {A : ℂ} {R : ℝ} (b : ℝ) (h : ‖A‖ ≤ R) : K2 A b ≤ K2r R b := by
  unfold K2 K2r KB KBr
  have : 0 ≤ |b| / 2 + ‖A‖ * ((2 * |b| + 1) / 4) := by positivity
  gcongr

theorem K1_le {A : ℂ} {R : ℝ} (b : ℝ) (h : ‖A‖ ≤ R) : K1 A b ≤ K1r R b := by
  unfold K1 K1r KB KBr
  gcongr

theorem cos_ac (x : ℝ) : 0 ≤ 1 - cos x ∧ 1 - cos x ≤ 2 :=
  ⟨by linarith [cos_le_one x], by linarith [neg_one_le_cos x]⟩

theorem ac_zero {x y : ℝ} (h0x : 0 ≤ 1 - cos x) (h0y : 0 ≤ 1 - cos y)
    (h : ¬ 0 < (1 - cos x) + (1 - cos y)) : 1 - cos x = 0 ∧ 1 - cos y = 0 := by
  constructor <;> linarith

theorem Fc_le {A : ℂ} {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hA : m ≤ A.re) (b : ℝ) (k : ℝ × ℝ) :
    ‖Fc A b k‖ ≤ K2 A b / m ^ 4 := by
  obtain ⟨ha0, ha2⟩ := cos_ac k.1
  obtain ⟨hc0, hc2⟩ := cos_ac k.2
  have hK : 0 ≤ K2 A b := by unfold K2; positivity
  unfold Fc
  by_cases hs : 0 < (1 - cos k.1) + (1 - cos k.2)
  · exact frac_le 4 hm hs (Gc_le A b ha0 ha2 hc0 hc2) (Pc_ge hm hm1 hA ha0 ha2 hc0 hc2)
  · obtain ⟨e1, e2⟩ := ac_zero ha0 hc0 hs
    rw [e1, e2, Gc_zero, zero_div, norm_zero]; positivity

theorem Fc'_le {A : ℂ} {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hA : m ≤ A.re) (b : ℝ) (k : ℝ × ℝ) :
    ‖Fc' A b k‖ ≤ K1 A b / m ^ 4 + 4 * K2 A b / m ^ 5 := by
  obtain ⟨ha0, ha2⟩ := cos_ac k.1
  obtain ⟨hc0, hc2⟩ := cos_ac k.2
  have hK : 0 ≤ K2 A b := by unfold K2; positivity
  have hK1 : 0 ≤ K1 A b := by unfold K1 KB; positivity
  unfold Fc'
  by_cases hs : 0 < (1 - cos k.1) + (1 - cos k.2)
  · set a := 1 - cos k.1
    set c := 1 - cos k.2
    have hP := Pc_ge hm hm1 hA ha0 ha2 hc0 hc2
    have t1 := frac_le 4 hm hs (Gc'_le A b ha0 ha2 hc0 hc2) hP
    have hN : ‖4 * Gc A b a c * ((a * c : ℝ) : ℂ)‖ ≤ (4 * K2 A b) * (a + c) ^ 5 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ha0 hc0)]
      obtain ⟨-, hac4⟩ := ac_le ha0 ha2 hc0 hc2
      have hG := Gc_le A b ha0 ha2 hc0 hc2
      have hs4 : a + c ≤ 4 := by linarith
      calc ‖(4 : ℂ)‖ * ‖Gc A b a c‖ * (a * c) ≤ 4 * (K2 A b * (a + c) ^ 4) * ((a + c) ^ 2 / 4) := by
            rw [show ‖(4 : ℂ)‖ = 4 by norm_num]
            gcongr
        _ = K2 A b * (a + c) ^ 5 * (a + c) := by ring
        _ ≤ K2 A b * (a + c) ^ 5 * 4 := by gcongr
        _ = 4 * K2 A b * (a + c) ^ 5 := by ring
    have t2 := frac_le 5 hm hs hN hP
    calc _ ≤ ‖Gc' A b a c / Pc A a c ^ 4‖ + ‖4 * Gc A b a c * ((a * c : ℝ) : ℂ) / Pc A a c ^ 5‖ :=
          norm_sub_le _ _
      _ ≤ _ := add_le_add t1 t2
  · obtain ⟨e1, e2⟩ := ac_zero ha0 hc0 hs
    rw [e1, e2, Pc_zero]
    simp only [zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 5 ≠ 0), div_zero, sub_zero,
      norm_zero]
    positivity

theorem Gc_hasDerivAt (A : ℂ) (b a c : ℝ) :
    HasDerivAt (fun A => Gc A b a c) (Gc' A b a c) A := by
  have hlin : HasDerivAt (fun A : ℂ => (r0f b a c : ℂ) + A * (rhof b a c : ℂ)) (rhof b a c : ℂ) A := by
    simpa using ((hasDerivAt_id' A).mul_const (rhof b a c : ℂ)).const_add (r0f b a c : ℂ)
  have hlin2 : HasDerivAt (fun A : ℂ => 1 - A - (b : ℂ)) (-1) A := by
    simpa using ((hasDerivAt_id' A).const_sub (1 : ℂ)).sub_const (b : ℂ)
  have h := (hlin.pow 2).add ((hlin2.pow 2).const_mul (wf a c : ℂ))
  unfold Gc Gc'
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem Pc_hasDerivAt (A : ℂ) (a c : ℝ) :
    HasDerivAt (fun A => Pc A a c) (((a * c : ℝ) : ℂ)) A := by
  unfold Pc
  simpa using ((hasDerivAt_id' A).mul_const (((a * c : ℝ) : ℂ))).const_add (p0f a c : ℂ)

theorem Fc_hasDerivAt {A : ℂ} (hA : 0 < A.re) (b : ℝ) (k : ℝ × ℝ) :
    HasDerivAt (fun A => Fc A b k) (Fc' A b k) A := by
  obtain ⟨ha0, ha2⟩ := cos_ac k.1
  obtain ⟨hc0, hc2⟩ := cos_ac k.2
  unfold Fc Fc'
  by_cases hs : 0 < (1 - cos k.1) + (1 - cos k.2)
  · have hm : 0 < min A.re 1 := lt_min hA one_pos
    have hPn := Pc_ge hm (min_le_right _ _) (min_le_left _ _) ha0 ha2 hc0 hc2
    have hP : Pc A (1 - cos k.1) (1 - cos k.2) ≠ 0 := by
      intro e; rw [e, norm_zero] at hPn; nlinarith
    have h := (Gc_hasDerivAt A b (1 - cos k.1) (1 - cos k.2)).div
      ((Pc_hasDerivAt A (1 - cos k.1) (1 - cos k.2)).pow 4) (pow_ne_zero 4 hP)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply]
    field_simp
  · obtain ⟨e1, e2⟩ := ac_zero ha0 hc0 hs
    rw [e1, e2]
    simp only [Gc_zero, Pc_zero, zero_div, zero_pow (by norm_num : 4 ≠ 0),
      zero_pow (by norm_num : 5 ≠ 0), div_zero, sub_zero]
    exact hasDerivAt_const A (0 : ℂ)

/-! ## Holomorphy of `A ↦ J(A, b)` on `Re A > 0` -/

theorem cont_ofReal2 {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Continuous fun k => (f k : ℂ) :=
  Complex.continuous_ofReal.comp hf

theorem Gc_cont (A : ℂ) (b : ℝ) : Continuous fun k : ℝ × ℝ => Gc A b (1 - cos k.1) (1 - cos k.2) := by
  have h0 := cont_ofReal2 (f := fun k : ℝ × ℝ => r0f b (1 - cos k.1) (1 - cos k.2))
    (by unfold r0f; fun_prop)
  have h1 := cont_ofReal2 (f := fun k : ℝ × ℝ => rhof b (1 - cos k.1) (1 - cos k.2))
    (by unfold rhof; fun_prop)
  have h2 := cont_ofReal2 (f := fun k : ℝ × ℝ => wf (1 - cos k.1) (1 - cos k.2))
    (by unfold wf; fun_prop)
  unfold Gc
  exact ((h0.add (continuous_const.mul h1)).pow 2).add (h2.mul (continuous_const.pow 2))

theorem Gc'_cont (A : ℂ) (b : ℝ) :
    Continuous fun k : ℝ × ℝ => Gc' A b (1 - cos k.1) (1 - cos k.2) := by
  have h0 := cont_ofReal2 (f := fun k : ℝ × ℝ => r0f b (1 - cos k.1) (1 - cos k.2))
    (by unfold r0f; fun_prop)
  have h1 := cont_ofReal2 (f := fun k : ℝ × ℝ => rhof b (1 - cos k.1) (1 - cos k.2))
    (by unfold rhof; fun_prop)
  have h2 := cont_ofReal2 (f := fun k : ℝ × ℝ => wf (1 - cos k.1) (1 - cos k.2))
    (by unfold wf; fun_prop)
  unfold Gc'
  exact ((continuous_const.mul (h0.add (continuous_const.mul h1))).mul h1).sub
    ((continuous_const.mul h2).mul continuous_const)

theorem Pc_cont (A : ℂ) : Continuous fun k : ℝ × ℝ => Pc A (1 - cos k.1) (1 - cos k.2) := by
  have h0 := cont_ofReal2 (f := fun k : ℝ × ℝ => p0f (1 - cos k.1) (1 - cos k.2))
    (by unfold p0f; fun_prop)
  have h1 := cont_ofReal2 (f := fun k : ℝ × ℝ => (1 - cos k.1) * (1 - cos k.2)) (by fun_prop)
  unfold Pc
  exact h0.add (continuous_const.mul h1)

theorem Fc_measurable (A : ℂ) (b : ℝ) : Measurable (Fc A b) :=
  (Gc_cont A b).measurable.div ((Pc_cont A).pow 4).measurable

theorem Fc'_measurable (A : ℂ) (b : ℝ) : Measurable (Fc' A b) := by
  have h1 := Gc'_cont A b
  have h3 : Continuous fun k : ℝ × ℝ => 4 * Gc A b (1 - cos k.1) (1 - cos k.2)
      * (((1 - cos k.1) * (1 - cos k.2) : ℝ) : ℂ) :=
    (continuous_const.mul (Gc_cont A b)).mul
      (cont_ofReal2 (f := fun k : ℝ × ℝ => (1 - cos k.1) * (1 - cos k.2)) (by fun_prop))
  exact (h1.measurable.div ((Pc_cont A).pow 4).measurable).sub
    (h3.measurable.div ((Pc_cont A).pow 5).measurable)

theorem bounded_integrableOn {f : ℝ × ℝ → ℂ} (hf : Measurable f) (C : ℝ) (h : ∀ k, ‖f k‖ ≤ C) :
    IntegrableOn f square :=
  IntegrableOn.of_bound square_finite hf.aestronglyMeasurable C (Eventually.of_forall h)

theorem Jc_hasDerivAt (b : ℝ) {A0 : ℂ} (h0 : 0 < A0.re) :
    HasDerivAt (fun A => Jc A b) (∫ k in square, Fc' A0 b k) A0 := by
  set r := A0.re / 2 with hr
  have hr0 : 0 < r := by positivity
  set m := min r 1 with hmdef
  have hm : 0 < m := lt_min hr0 one_pos
  set R := ‖A0‖ + r
  have hball : ∀ A ∈ Metric.ball A0 r, m ≤ A.re ∧ ‖A‖ ≤ R := by
    intro A hA
    rw [Metric.mem_ball, dist_eq_norm] at hA
    have h1 : |A.re - A0.re| ≤ ‖A - A0‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    constructor
    · have := (abs_le.mp h1).1
      have : r ≤ A.re := by linarith
      exact (min_le_left _ _).trans this
    · have := norm_le_norm_add_norm_sub' A A0
      calc ‖A‖ ≤ ‖A0‖ + ‖A - A0‖ := by
            have := norm_sub_norm_le A A0; linarith
        _ ≤ R := by linarith
  have hm0 : 0 < min A0.re 1 := lt_min h0 one_pos
  have hint : Integrable (Fc A0 b) (volume.restrict square) :=
    bounded_integrableOn (Fc_measurable A0 b) _
      (Fc_le hm0 (min_le_right _ _) (min_le_left _ _) b)
  set C := K1r R b / m ^ 4 + 4 * K2r R b / m ^ 5
  have hbound : ∀ k, ∀ A ∈ Metric.ball A0 r, ‖Fc' A b k‖ ≤ C := by
    intro k A hA
    obtain ⟨hAm, hAR⟩ := hball A hA
    refine (Fc'_le hm (min_le_right _ _) hAm b k).trans ?_
    exact add_le_add (div_le_div_of_nonneg_right (K1_le b hAR) (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (K2_le b hAR) (by norm_num))
        (by positivity))
  haveI : IsFiniteMeasure (volume.restrict square) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact square_finite⟩
  have hCint : Integrable (fun _ : ℝ × ℝ => C) (volume.restrict square) := integrable_const C
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds A0 hr0)
    (Eventually.of_forall fun A => (Fc_measurable A b).aestronglyMeasurable) hint
    (Fc'_measurable A0 b).aestronglyMeasurable (ae_of_all _ fun k A hA => hbound k A hA) hCint
    (ae_of_all _ fun k A hA => Fc_hasDerivAt (lt_of_lt_of_le hm (hball A hA).1) b k)).2

/-! ## The right side: eq. `appK:33` with complex `A` -/

def L3F (t : ℂ) (s : ℝ) : ℂ := (s : ℂ) ^ 6 / (1 + t * (s : ℂ) ^ 2)
def L3F' (t : ℂ) (s : ℝ) : ℂ := -((s : ℂ) ^ 8 / (1 + t * (s : ℂ) ^ 2) ^ 2)

/-- `L₃(t) = ∫₀¹ s⁶/(1 + t s²) ds`, complex `t`. -/
def L3c (t : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, L3F t s

theorem one_ts_re {t : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : -1 + δ ≤ t.re) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : δ ≤ ‖1 + t * (s : ℂ) ^ 2‖ := by
  have hre : (1 + t * (s : ℂ) ^ 2).re = 1 + t.re * s ^ 2 := by
    simp [Complex.add_re, Complex.mul_re, pow_two]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs2' : 0 ≤ s ^ 2 := sq_nonneg s
  calc δ ≤ 1 + t.re * s ^ 2 := by
        rcases le_total 0 t.re with h | h
        · nlinarith
        · nlinarith
    _ = (1 + t * (s : ℂ) ^ 2).re := hre.symm
    _ ≤ ‖1 + t * (s : ℂ) ^ 2‖ := Complex.re_le_norm _

theorem L3F_cont (t : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : -1 + δ ≤ t.re) :
    ContinuousOn (L3F t) (Set.uIcc 0 1) := by
  have c1 : Continuous (fun s : ℝ => (s : ℂ) ^ 6) := Complex.continuous_ofReal.pow 6
  have c2 : Continuous (fun s : ℝ => 1 + t * (s : ℂ) ^ 2) :=
    continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.pow 2))
  refine c1.continuousOn.div c2.continuousOn (fun s hs => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hs
  have := one_ts_re hδ hδ1 ht hs.1 hs.2
  intro e; rw [e, norm_zero] at this; linarith

theorem L3F'_cont (t : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : -1 + δ ≤ t.re) :
    ContinuousOn (L3F' t) (Set.uIcc 0 1) := by
  have c1 : Continuous (fun s : ℝ => (s : ℂ) ^ 8) := Complex.continuous_ofReal.pow 8
  have c2 : Continuous (fun s : ℝ => (1 + t * (s : ℂ) ^ 2) ^ 2) :=
    (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.pow 2))).pow 2
  refine (c1.continuousOn.div c2.continuousOn (fun s hs => ?_)).neg
  rw [Set.uIcc_of_le zero_le_one] at hs
  have := one_ts_re hδ hδ1 ht hs.1 hs.2
  apply pow_ne_zero; intro e; rw [e, norm_zero] at this; linarith

theorem L3F_hasDerivAt {t : ℂ} {s : ℝ} (hne : 1 + t * (s : ℂ) ^ 2 ≠ 0) :
    HasDerivAt (fun t => L3F t s) (L3F' t s) t := by
  have h1 : HasDerivAt (fun t : ℂ => 1 + t * (s : ℂ) ^ 2) ((s : ℂ) ^ 2) t := by
    simpa using ((hasDerivAt_id' t).mul_const ((s : ℂ) ^ 2)).const_add (1 : ℂ)
  have := (hasDerivAt_const t ((s : ℂ) ^ 6)).div h1 hne
  unfold L3F L3F'
  refine this.congr_deriv ?_
  field_simp
  ring

theorem L3c_hasDerivAt {t0 : ℂ} (h0 : -1 < t0.re) :
    HasDerivAt L3c (∫ s in (0 : ℝ)..1, L3F' t0 s) t0 := by
  set r := (t0.re + 1) / 2 with hr
  have hr0 : 0 < r := by linarith
  set δ := min r 1
  have hδ : 0 < δ := lt_min hr0 one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hball : ∀ t ∈ Metric.ball t0 r, -1 + δ ≤ t.re := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm] at ht
    have h1 : |t.re - t0.re| ≤ ‖t - t0‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have := (abs_le.mp h1).1
    have : δ ≤ r := min_le_left _ _
    linarith
  have ht0 : t0 ∈ Metric.ball t0 r := Metric.mem_ball_self hr0
  have hs : Metric.ball t0 r ∈ 𝓝 t0 := Metric.ball_mem_nhds t0 hr0
  have hF_meas : ∀ᶠ t in 𝓝 t0, AEStronglyMeasurable (L3F t) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [hs] with t ht
    exact ((L3F_cont t hδ hδ1 (hball t ht)).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (L3F t0) volume 0 1 :=
    (L3F_cont t0 hδ hδ1 (hball t0 ht0)).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (L3F' t0) (volume.restrict (Set.uIoc 0 1)) :=
    ((L3F'_cont t0 hδ hδ1 (hball t0 ht0)).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  have hΙ : ∀ s ∈ Set.uIoc (0 : ℝ) 1, 0 ≤ s ∧ s ≤ 1 := by
    intro s hs; rw [Set.uIoc_of_le zero_le_one] at hs; exact ⟨hs.1.le, hs.2⟩
  have h_bound : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ t ∈ Metric.ball t0 r, ‖L3F' t s‖ ≤ 1 / δ ^ 2 := by
    refine ae_of_all _ fun s hs t ht => ?_
    obtain ⟨hs0, hs1⟩ := hΙ s hs
    have hd := one_ts_re hδ hδ1 (hball t ht) hs0 hs1
    unfold L3F'
    rw [norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs0, div_le_div_iff₀ (pow_pos (lt_of_lt_of_le hδ hd) 2) (by positivity)]
    have : s ^ 8 ≤ 1 := pow_le_one₀ hs0 hs1
    calc s ^ 8 * δ ^ 2 ≤ 1 * δ ^ 2 := by gcongr
      _ ≤ 1 * ‖1 + t * (s : ℂ) ^ 2‖ ^ 2 := by gcongr
  have hbint : IntervalIntegrable (fun _ : ℝ => 1 / δ ^ 2) volume 0 1 := intervalIntegrable_const
  have h_diff : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ t ∈ Metric.ball t0 r, HasDerivAt (fun t => L3F t s) (L3F' t s) t := by
    refine ae_of_all _ fun s hs t ht => ?_
    obtain ⟨hs0, hs1⟩ := hΙ s hs
    have hd := one_ts_re hδ hδ1 (hball t ht) hs0 hs1
    exact L3F_hasDerivAt (by intro e; rw [e, norm_zero] at hd; linarith)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound hbint h_diff).2

theorem L3c_real {t : ℝ} (ht : -1 < t) : L3c (t : ℂ) = (L3 t : ℂ) := by
  unfold L3c L3 L3F
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  push_cast
  ring

def rho0c (t : ℂ) : ℂ := (69 + 20 * t + 7 * t ^ 2 + 10 * t ^ 3 - 6 * t ^ 4) / 240
def rho1c (t : ℂ) : ℂ := -(22 - 3 * t - 2 * t ^ 2 + 3 * t ^ 3) / 30
def rho2c (t : ℂ) : ℂ := (32 + 7 * t - 2 * t ^ 2 + 3 * t ^ 3) / 30

/-- `j_k` in the form of eq. `appK:33`, complex `A`. -/
def jtc (ρ : ℂ → ℂ) (σ : ℂ → ℂ) (A : ℂ) : ℂ :=
  (ρ (2 * A - 1) - A ^ 2 * σ A * (2 * A - 1) * L3c (2 * A - 1)) / A

def Rc (A : ℂ) (b : ℝ) : ℂ :=
  (π : ℂ) * (jtc rho0c (fun A => -2 * (A - 1) ^ 2) A
    + jtc rho1c (fun A => -4 * (A - 1)) A * (b : ℂ) + jtc rho2c (fun A => 4 * (A - 1)) A * (b : ℂ) ^ 2)

theorem Rc_real {A : ℝ} (hA : 0 < A) (b : ℝ) :
    Rc (A : ℂ) b = ((π * (jt0 A + jt1 A * b + jt2 A * b ^ 2) : ℝ) : ℂ) := by
  have hL : L3c (2 * (A : ℂ) - 1) = (L3 (2 * A - 1) : ℂ) := by
    rw [← L3c_real (by linarith)]; push_cast; ring_nf
  unfold Rc jtc jt0 jt1 jt2 rho0 rho1 rho2 sig0 sig1 sig2 rho0c rho1c rho2c
  rw [hL]
  push_cast
  ring

theorem jtc_differentiableAt (ρ σ : ℂ → ℂ) (hρ : Differentiable ℂ ρ) (hσ : Differentiable ℂ σ)
    {A : ℂ} (hA : 0 < A.re) : DifferentiableAt ℂ (jtc ρ σ) A := by
  have hA0 : A ≠ 0 := by intro e; rw [e, Complex.zero_re] at hA; linarith
  have hre : -1 < (2 * A - 1).re := by
    simp [Complex.sub_re, Complex.mul_re]; linarith
  have hlin : DifferentiableAt ℂ (fun A : ℂ => 2 * A - 1) A := by fun_prop
  have hL0 : DifferentiableAt ℂ L3c (2 * A - 1) := (L3c_hasDerivAt hre).differentiableAt
  have hL : DifferentiableAt ℂ (fun A : ℂ => L3c (2 * A - 1)) A :=
    DifferentiableAt.comp (g := L3c) (f := fun A : ℂ => 2 * A - 1) A hL0 hlin
  have hr : DifferentiableAt ℂ (fun A : ℂ => ρ (2 * A - 1)) A :=
    DifferentiableAt.comp (g := ρ) (f := fun A : ℂ => 2 * A - 1) A (hρ (2 * A - 1)) hlin
  have hid : DifferentiableAt ℂ (fun A : ℂ => A) A := by fun_prop
  have hs : DifferentiableAt ℂ (fun A : ℂ => A ^ 2 * σ A * (2 * A - 1) * L3c (2 * A - 1)) A :=
    (((hid.pow 2).mul (hσ A)).mul hlin).mul hL
  unfold jtc
  exact (hr.sub hs).div hid hA0

end Qgeo
