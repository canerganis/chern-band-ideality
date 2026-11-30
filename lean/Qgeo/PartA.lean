import Qgeo.Defs

/-!
# Part A: the exact identities of `cert_kappa1.py`

app_kappa1.tex, eq. `appK:32`, eq. `appK:33` and Step 2 of the proof of Proposition `appK:prop5`.

All statements here are identities of rational functions (proved by `field_simp`/`ring`), except
`L_eq`, which is the integral identity `L = 1 - t/3 + t²/5 - t³ L₃` (eq. `appK:32`).
-/

noncomputable section

namespace Qgeo

open intervalIntegral

/-! ## Closed forms as functions of `A` and of the value `ℓ` of `L` -/

/-- The closed form of `j₀` with `L` replaced by an arbitrary number `ℓ`. -/
def J0 (A ℓ : ℝ) : ℝ :=
  ((20 * A ^ 4 - 24 * A ^ 3 + 9 * A ^ 2 - 2 * A + 2) / (12 * A)
    - 2 * A * (A - 1) ^ 2 * ℓ) / (2 * A - 1) ^ 2

/-- The closed form of `j₁` with `L` replaced by `ℓ`. -/
def J1 (A ℓ : ℝ) : ℝ :=
  (2 * (4 * A ^ 3 - 7 * A ^ 2 + 3 * A - 1) / (3 * A) - 4 * A * (A - 1) * ℓ) / (2 * A - 1) ^ 2

/-- The closed form of `j₂` with `L` replaced by `ℓ`. -/
def J2 (A ℓ : ℝ) : ℝ :=
  (2 * (3 * A ^ 2 - 2 * A + 1) / (3 * A) + 4 * A * (A - 1) * ℓ) / (2 * A - 1) ^ 2

theorem j0_eq (A : ℝ) : j0 A = J0 A (L (2 * A - 1)) := rfl
theorem j1_eq (A : ℝ) : j1 A = J1 A (L (2 * A - 1)) := rfl
theorem j2_eq (A : ℝ) : j2 A = J2 A (L (2 * A - 1)) := rfl

/-- `Δ_I = 4 j₂ (j₀ - 31/96) - j₁²` (proof of Proposition `appK:prop5`, Step 1), as a function
of `A` and `ℓ`. -/
def DI (A ℓ : ℝ) : ℝ := 4 * J2 A ℓ * (J0 A ℓ - 31 / 96) - J1 A ℓ ^ 2

/-- `Δ_II = 4 j₂ (j₀ - 31/(192 A)) - j₁²`, as a function of `A` and `ℓ`. -/
def DII (A ℓ : ℝ) : ℝ := 4 * J2 A ℓ * (J0 A ℓ - 31 / (192 * A)) - J1 A ℓ ^ 2

/-! ## eq. `appK:33` -/

/-- `L₃(t) = ∫₀¹ s⁶ / (1 + t s²) ds`. -/
def L3 (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s ^ 6 / (1 + t * s ^ 2)

/-- Right side of eq. `appK:32`, with `M` in place of `L₃(t)`. -/
def Lpoly (t M : ℝ) : ℝ := 1 - t / 3 + t ^ 2 / 5 - t ^ 3 * M

def rho0 (t : ℝ) : ℝ := (69 + 20 * t + 7 * t ^ 2 + 10 * t ^ 3 - 6 * t ^ 4) / 240
def rho1 (t : ℝ) : ℝ := -(22 - 3 * t - 2 * t ^ 2 + 3 * t ^ 3) / 30
def rho2 (t : ℝ) : ℝ := (32 + 7 * t - 2 * t ^ 2 + 3 * t ^ 3) / 30
def sig0 (A : ℝ) : ℝ := -2 * (A - 1) ^ 2
def sig1 (A : ℝ) : ℝ := -4 * (A - 1)
def sig2 (A : ℝ) : ℝ := 4 * (A - 1)

theorem aj0 (A M : ℝ) (hA : A ≠ 0) (ht : 2 * A - 1 ≠ 0) :
    A * J0 A (Lpoly (2 * A - 1) M) = rho0 (2 * A - 1) - A ^ 2 * sig0 A * (2 * A - 1) * M := by
  unfold J0 Lpoly rho0 sig0
  have ht' : A * 2 - 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

theorem aj1 (A M : ℝ) (hA : A ≠ 0) (ht : 2 * A - 1 ≠ 0) :
    A * J1 A (Lpoly (2 * A - 1) M) = rho1 (2 * A - 1) - A ^ 2 * sig1 A * (2 * A - 1) * M := by
  unfold J1 Lpoly rho1 sig1
  have ht' : A * 2 - 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

theorem aj2 (A M : ℝ) (hA : A ≠ 0) (ht : 2 * A - 1 ≠ 0) :
    A * J2 A (Lpoly (2 * A - 1) M) = rho2 (2 * A - 1) - A ^ 2 * sig2 A * (2 * A - 1) * M := by
  unfold J2 Lpoly rho2 sig2
  have ht' : A * 2 - 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-! ## The polynomials `E_I`, `E_II` (Step 2) -/

def EI (t M : ℝ) : ℝ :=
  (-497/7200) + (5/96) * M + (761/7200) * t + (-101/240) * t * M + (93/800) * t^2
  + (-11/20) * t^2 * M + (-1/4) * t^2 * M^2 + (-73/800) * t^3 + (37/80) * t^3 * M
  + (-1/2) * t^3 * M^2 + (-17/1800) * t^4 + (223/480) * t^4 * M + (1/4) * t^4 * M^2
  + (1/75) * t^5 + (-17/120) * t^5 * M + 1 * t^5 * M^2 + (-1/100) * t^6 + (1/30) * t^6 * M
  + (1/4) * t^6 * M^2 + (1/10) * t^7 * M + (-1/2) * t^7 * M^2 + (-1/4) * t^8 * M^2

def EII (t M : ℝ) : ℝ :=
  (4463/7200) + (5/96) * M + (923/3600) * t + (-47/480) * t * M + (527/7200) * t^2
  + (-109/480) * t^2 * M + (-1/4) * t^2 * M^2 + (-2/75) * t^3 + (67/480) * t^3 * M
  + (-1/2) * t^3 * M^2 + (-17/1800) * t^4 + (17/120) * t^4 * M + (1/4) * t^4 * M^2
  + (1/75) * t^5 + (-17/120) * t^5 * M + 1 * t^5 * M^2 + (-1/100) * t^6 + (1/30) * t^6 * M
  + (1/4) * t^6 * M^2 + (1/10) * t^7 * M + (-1/2) * t^7 * M^2 + (-1/4) * t^8 * M^2

/-- `A² Δ_I = t E_I(t, M)` when `L = 1 - t/3 + t²/5 - t³ M`, `t = 2A - 1`. -/
theorem DI_eq (A M : ℝ) (hA : A ≠ 0) (ht : 2 * A - 1 ≠ 0) :
    A ^ 2 * DI A (Lpoly (2 * A - 1) M) = (2 * A - 1) * EI (2 * A - 1) M := by
  have h0 := aj0 A M hA ht
  have h1 := aj1 A M hA ht
  have h2 := aj2 A M hA ht
  have key : A ^ 2 * DI A (Lpoly (2 * A - 1) M)
      = 4 * (A * J2 A (Lpoly (2 * A - 1) M)) * (A * J0 A (Lpoly (2 * A - 1) M) - 31 / 96 * A)
        - (A * J1 A (Lpoly (2 * A - 1) M)) ^ 2 := by
    unfold DI; ring
  rw [key, h0, h1, h2]
  unfold rho0 rho1 rho2 sig0 sig1 sig2 EI
  ring

/-- `A² Δ_II = t E_II(t, M)` when `L = 1 - t/3 + t²/5 - t³ M`, `t = 2A - 1`. -/
theorem DII_eq (A M : ℝ) (hA : A ≠ 0) (ht : 2 * A - 1 ≠ 0) :
    A ^ 2 * DII A (Lpoly (2 * A - 1) M) = (2 * A - 1) * EII (2 * A - 1) M := by
  have h0 := aj0 A M hA ht
  have h1 := aj1 A M hA ht
  have h2 := aj2 A M hA ht
  have key : A ^ 2 * DII A (Lpoly (2 * A - 1) M)
      = 4 * (A * J2 A (Lpoly (2 * A - 1) M)) * (A * J0 A (Lpoly (2 * A - 1) M) - 31 / 192)
        - (A * J1 A (Lpoly (2 * A - 1) M)) ^ 2 := by
    unfold DII; field_simp
  rw [key, h0, h1, h2]
  unfold rho0 rho1 rho2 sig0 sig1 sig2 EII
  ring

theorem EI_at_zero : EI 0 (1 / 7) = -97 / 1575 := by norm_num [EI]
theorem EII_at_zero : EII 0 (1 / 7) = 988 / 1575 := by norm_num [EII]

/-! ## Tail forms (Step 2): `W = L U + ω V` and `Y₁` -/

def U (ω ℓ : ℝ) : ℝ :=
  80/3 - 160/3 * ω + 53/3 * ω^2 + 50/3 * ω^3 - 91/12 * ω^4 - 1/12 * ω^5
  + ℓ * (-32 + 80 * ω - 64 * ω^2 + 16 * ω^3)

def V (ω : ℝ) : ℝ :=
  56/9 - 33/2 * ω^2 + 121/6 * ω^3 - 299/24 * ω^4 + 47/12 * ω^5 - 31/72 * ω^6

def W (ω ℓ : ℝ) : ℝ := ℓ * U ω ℓ + ω * V ω

def Y1 (A Λ : ℝ) : ℝ :=
  17/36 - 5/6 * A - 49/36 * A^2 + 53/9 * A^3 - 31/3 * A^4 + 56/9 * A^5
  + Λ * (-8/3 + 21/2 * A - 179/6 * A^2 + 208/3 * A^3 - 74 * A^4 + 80/3 * A^5)
  + Λ^2 * (16 * A - 64 * A^2 + 80 * A^3 - 32 * A^4)

/-- `A² t⁴ Δ_II = A⁷ W(1/A, L)`. -/
theorem DII_tail (A ℓ : ℝ) (hA : A ≠ 0) (ht : 2 * A - 1 ≠ 0) :
    A ^ 2 * (2 * A - 1) ^ 4 * DII A ℓ = A ^ 7 * W (1 / A) ℓ := by
  unfold DII J0 J1 J2 W U V
  have ht' : A * 2 - 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- `A² t⁴ Δ_I = A Y₁(A, A L)`. -/
theorem DI_tail (A ℓ : ℝ) (hA : A ≠ 0) (ht : 2 * A - 1 ≠ 0) :
    A ^ 2 * (2 * A - 1) ^ 4 * DI A ℓ = A * Y1 A (A * ℓ) := by
  unfold DI J0 J1 J2 Y1
  have ht' : A * 2 - 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-! ## eq. `appK:32`: `L = 1 - t/3 + t²/5 - t³ L₃` -/

theorem one_add_pos {t s : ℝ} (ht : -1 < t) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
    0 < 1 + t * s ^ 2 := by
  rw [Set.uIcc_of_le zero_le_one] at hs
  obtain ⟨h0, h1⟩ := hs
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs2' : 0 ≤ s ^ 2 := sq_nonneg s
  rcases le_or_gt 0 t with h | h
  · nlinarith
  · nlinarith

theorem L3_integrable {t : ℝ} (ht : -1 < t) :
    IntervalIntegrable (fun s : ℝ => s ^ 6 / (1 + t * s ^ 2)) MeasureTheory.volume 0 1 := by
  have h : ContinuousOn (fun s : ℝ => s ^ 6 / (1 + t * s ^ 2)) (Set.uIcc 0 1) :=
    ContinuousOn.div (continuous_pow 6).continuousOn
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
      (fun s hs => (one_add_pos ht hs).ne')
  exact h.intervalIntegrable

theorem L_eq {t : ℝ} (ht : -1 < t) : L t = Lpoly t (L3 t) := by
  have hcongr : Set.EqOn (fun s : ℝ => 1 / (1 + t * s ^ 2))
      (fun s => ((1 - t * s ^ 2) + t ^ 2 * s ^ 4) - t ^ 3 * (s ^ 6 / (1 + t * s ^ 2)))
      (Set.uIcc 0 1) := by
    intro s hs
    have := (one_add_pos ht hs).ne'
    simp only
    field_simp
    ring
  have i1 : IntervalIntegrable (fun s : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have i2 : IntervalIntegrable (fun s : ℝ => t * s ^ 2) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ => t * s ^ 2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun s : ℝ => t ^ 2 * s ^ 4) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ => t ^ 2 * s ^ 4).intervalIntegrable _ _
  have i12 : IntervalIntegrable (fun s : ℝ => 1 - t * s ^ 2) MeasureTheory.volume 0 1 :=
    i1.sub i2
  have i123 : IntervalIntegrable (fun s : ℝ => (1 - t * s ^ 2) + t ^ 2 * s ^ 4)
      MeasureTheory.volume 0 1 := i12.add i3
  unfold L L3 Lpoly
  rw [integral_congr hcongr, integral_sub i123 ((L3_integrable ht).const_mul _),
    integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_pow, integral_pow]
  norm_num
  ring

end Qgeo
