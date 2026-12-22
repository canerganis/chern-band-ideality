import Qgeo.EulerRouteA

/-!
Wrong-statement control for `lemma43_kernel` of `EulerRouteA.lean` (kept apart because its error
message prints a very long context). A copy of the main statement with one change and the same proof.
It must fail to compile.
-/

namespace EulerRouteA

open EulerLocal

/-- `κ Q₀` with the wrong sign of the `xy` entry. -/
def kQ0w (κ : ℝ) : Poly3 :=
  ⟨Z0, Z0, Z0, ⟨0, 0, 0, κ, 0, 0⟩, ⟨0, κ, 0, 0, 0, 0⟩, ⟨κ, 0, 0, 0, 0, 0⟩, Z0, Z0, Z0, Z0⟩

/-- CONTROL: `Q₀` with the wrong sign of the `xy` entry (`kQ0w`); the target equation for the `xy` coefficient is changed accordingly. The statement is then false. -/
theorem lemma43_kernel_wrong (P : Poly3) (hdeg : P.c6 = Z0 ∧ P.c7 = Z0 ∧ P.c8 = Z0 ∧ P.c9 = Z0) :
    UZero P ↔ ∃ κ : ℝ, P = kQ0w κ := by
  constructor
  · intro hU
    obtain ⟨h6, h7, h8, h9⟩ := hdeg
    have s1 := hU 0 1 0 (by norm_num) (by norm_num) ⟨1, 0, 0⟩
    have s1x := congrArg V3.x s1
    have s1y := congrArg V3.y s1
    have s1z := congrArg V3.z s1
    have s2 := hU 0 1 0 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s2x := congrArg V3.x s2
    have s2y := congrArg V3.y s2
    have s2z := congrArg V3.z s2
    have s3 := hU 0 0 1 (by norm_num) (by norm_num) ⟨0, 1, 0⟩
    have s3x := congrArg V3.x s3
    have s3y := congrArg V3.y s3
    have s3z := congrArg V3.z s3
    have s4 := hU 0 0 1 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s4x := congrArg V3.x s4
    have s4y := congrArg V3.y s4
    have s4z := congrArg V3.z s4
    have s5 := hU 0 (3/5) (4/5) (by norm_num) (by norm_num) ⟨(3/5), (4/5), 0⟩
    have s5x := congrArg V3.x s5
    have s5y := congrArg V3.y s5
    have s5z := congrArg V3.z s5
    have s6 := hU 0 (3/5) (4/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s6x := congrArg V3.x s6
    have s6y := congrArg V3.y s6
    have s6z := congrArg V3.z s6
    have s7 := hU 0 (4/5) (3/5) (by norm_num) (by norm_num) ⟨(4/5), (3/5), 0⟩
    have s7x := congrArg V3.x s7
    have s7y := congrArg V3.y s7
    have s7z := congrArg V3.z s7
    have s8 := hU 0 (4/5) (3/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s8x := congrArg V3.x s8
    have s8y := congrArg V3.y s8
    have s8z := congrArg V3.z s8
    have s9 := hU 1 1 0 (by norm_num) (by norm_num) ⟨1, 0, 0⟩
    have s9x := congrArg V3.x s9
    have s9y := congrArg V3.y s9
    have s9z := congrArg V3.z s9
    have s10 := hU 1 1 0 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s10x := congrArg V3.x s10
    have s10y := congrArg V3.y s10
    have s10z := congrArg V3.z s10
    have s11 := hU 1 0 1 (by norm_num) (by norm_num) ⟨0, 1, 0⟩
    have s11x := congrArg V3.x s11
    have s11y := congrArg V3.y s11
    have s11z := congrArg V3.z s11
    have s12 := hU 1 0 1 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s12x := congrArg V3.x s12
    have s12y := congrArg V3.y s12
    have s12z := congrArg V3.z s12
    have s13 := hU 1 (3/5) (4/5) (by norm_num) (by norm_num) ⟨(3/5), (4/5), 0⟩
    have s13x := congrArg V3.x s13
    have s13y := congrArg V3.y s13
    have s13z := congrArg V3.z s13
    have s14 := hU 1 (3/5) (4/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s14x := congrArg V3.x s14
    have s14y := congrArg V3.y s14
    have s14z := congrArg V3.z s14
    have s15 := hU 1 (4/5) (3/5) (by norm_num) (by norm_num) ⟨(4/5), (3/5), 0⟩
    have s15x := congrArg V3.x s15
    have s15y := congrArg V3.y s15
    have s15z := congrArg V3.z s15
    have s16 := hU 1 (4/5) (3/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s16x := congrArg V3.x s16
    have s16y := congrArg V3.y s16
    have s16z := congrArg V3.z s16
    have s17 := hU (-1) 1 0 (by norm_num) (by norm_num) ⟨1, 0, 0⟩
    have s17x := congrArg V3.x s17
    have s17y := congrArg V3.y s17
    have s17z := congrArg V3.z s17
    have s18 := hU (-1) 1 0 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s18x := congrArg V3.x s18
    have s18y := congrArg V3.y s18
    have s18z := congrArg V3.z s18
    have s19 := hU (-1) 0 1 (by norm_num) (by norm_num) ⟨0, 1, 0⟩
    have s19x := congrArg V3.x s19
    have s19y := congrArg V3.y s19
    have s19z := congrArg V3.z s19
    have s20 := hU (-1) 0 1 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s20x := congrArg V3.x s20
    have s20y := congrArg V3.y s20
    have s20z := congrArg V3.z s20
    have s21 := hU (-1) (3/5) (4/5) (by norm_num) (by norm_num) ⟨(3/5), (4/5), 0⟩
    have s21x := congrArg V3.x s21
    have s21y := congrArg V3.y s21
    have s21z := congrArg V3.z s21
    have s22 := hU (-1) (3/5) (4/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s22x := congrArg V3.x s22
    have s22y := congrArg V3.y s22
    have s22z := congrArg V3.z s22
    have s23 := hU (-1) (4/5) (3/5) (by norm_num) (by norm_num) ⟨(4/5), (3/5), 0⟩
    have s23x := congrArg V3.x s23
    have s23y := congrArg V3.y s23
    have s23z := congrArg V3.z s23
    have s24 := hU (-1) (4/5) (3/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s24x := congrArg V3.x s24
    have s24y := congrArg V3.y s24
    have s24z := congrArg V3.z s24
    simp only [mv, piU, eval, ev, Mv0, Mv1, Mv2, h6, h7, h8, h9, Z0] at s1x s1y s1z s2x s2y s2z s3x s3y s3z s4x s4y s4z s5x s5y s5z s6x s6y s6z s7x s7y s7z s8x s8y s8z s9x s9y s9z s10x s10y s10z s11x s11y s11z s12x s12y s12z s13x s13y s13z s14x s14y s14z s15x s15y s15z s16x s16y s16z s17x s17y s17z s18x s18y s18z s19x s19y s19z s20x s20y s20z s21x s21y s21z s22x s22y s22z s23x s23y s23z s24x s24y s24z
    have e0a00 : P.c0.a00 = 0 := by linear_combination (1) * s1x
    have e0a01 : P.c0.a01 = 0 := by linear_combination (1) * s1y
    have e0a02 : P.c0.a02 = 0 := by linear_combination (1) * s1z
    have e0a11 : P.c0.a11 = 0 := by linear_combination (1) * s3y
    have e0a12 : P.c0.a12 = 0 := by linear_combination (1) * s2y
    have e0a22 : P.c0.a22 = 0 := by linear_combination (1) * s2z
    have e1a00 : P.c1.a00 = 0 := by linear_combination (1/2) * s9x + (-1/2) * s17x
    have e1a01 : P.c1.a01 = 0 := by linear_combination (1/2) * s9y + (-1/2) * s17y
    have e1a02 : P.c1.a02 = 0 := by linear_combination (1/2) * s9z + (-1/2) * s17z
    have e1a11 : P.c1.a11 = 0 := by linear_combination (-3/8) * s9y + (-1/2) * s11x + (-2/3) * s11y + (25/24) * s13y + (3/8) * s17y + (1/2) * s19x + (2/3) * s19y + (-25/24) * s21y
    have e1a12 : P.c1.a12 = 0 := by linear_combination (1/2) * s10y + (-1/2) * s18y
    have e1a22 : P.c1.a22 = 0 := by linear_combination (1/2) * s10z + (-1/2) * s18z
    have e2a00 : P.c2.a00 = 0 := by linear_combination (-3/8) * s9x + (-1/2) * s9y + (-2/3) * s11x + (25/24) * s13x + (3/8) * s17x + (1/2) * s17y + (2/3) * s19x + (-25/24) * s21x
    have e2a01 : P.c2.a01 = 0 := by linear_combination (1/2) * s11x + (-1/2) * s19x
    have e2a02 : P.c2.a02 = 0 := by linear_combination (-3) * s9z + (7/2) * s12x + (-25/2) * s14x + (25/2) * s16x + (-1/2) * s17z
    have e2a11 : P.c2.a11 = 0 := by linear_combination (1/2) * s11y + (-1/2) * s19y
    have e2a12 : P.c2.a12 = 0 := by linear_combination (-3) * s10y + (7/2) * s11z + (-125/8) * s13z + (75/8) * s14x + (125/6) * s15z + (-50/3) * s16x + (-1/2) * s18y
    have e2a22 : P.c2.a22 = 0 := by linear_combination (-3) * s10z + (7/2) * s12z + (-25/2) * s14z + (25/2) * s16z + (-1/2) * s18z
    have e3a00 : P.c3.a00 = 0 := by linear_combination (-1) * s1x + (1/2) * s9x + (1/2) * s17x
    have e3a01 : P.c3.a01 = 0 := by linear_combination (-1) * s1y + (1/2) * s9y + (1/2) * s17y
    have e3a02 : P.c3.a02 = 0 := by linear_combination (-1) * s1z + (1/2) * s9z + (1/2) * s17z
    have e3a12 : P.c3.a12 = 0 := by linear_combination (-1) * s2y + (1/2) * s10y + (1/2) * s18y
    have e3a22 : P.c3.a22 = 0 := by linear_combination (-1) * s2z + (1/2) * s10z + (1/2) * s18z
    have e4a00 : P.c4.a00 = 0 := by linear_combination (-15/8) * s9x + (-1/2) * s9y + (4/3) * s11x + (-125/24) * s13x + (125/21) * s15x + (-5/24) * s17x + (-1/2) * s17y + (-1/3) * s19x + (125/168) * s21x
    have e4a01 : P.c4.a01 = P.c3.a11 := by linear_combination (-1) * s3y + (-15/8) * s9y + (4/3) * s11y + (-125/24) * s13y + (125/21) * s15y + (-5/24) * s17y + (-1/3) * s19y + (125/168) * s21y
    have e4a02 : P.c4.a02 = 0 := by linear_combination (-5/2) * s12x + (25/4) * s14x + (-25/6) * s16x + (5/12) * s17z
    have e4a11 : P.c4.a11 = 0 := by linear_combination (9/8) * s9y + (-1/2) * s11x + (-5/3) * s11y + (125/24) * s13y + (-125/28) * s15y + (-1/8) * s17y + (-1/2) * s19x + (-5/12) * s19y + (125/168) * s21y
    have e4a12 : P.c4.a12 = 0 := by linear_combination (-5/2) * s11z + (125/16) * s13z + (-75/16) * s14x + (-125/18) * s15z + (50/9) * s16x + (5/12) * s18y
    have e4a22 : P.c4.a22 = 0 := by linear_combination (-5/2) * s12z + (25/4) * s14z + (-25/6) * s16z + (5/12) * s18z
    have e5a00 : P.c5.a00 = P.c3.a11 := by linear_combination (-1) * s1x + (1) * s3y + (9/8) * s9x + (15/8) * s9y + (-5/3) * s11x + (-4/3) * s11y + (125/24) * s13x + (125/24) * s13y + (-125/28) * s15x + (-125/21) * s15y + (-1/8) * s17x + (5/24) * s17y + (-5/12) * s19x + (1/3) * s19y + (125/168) * s21x + (-125/168) * s21y
    have e5a01 : P.c5.a01 = 0 := by linear_combination (-1) * s1y + (1/2) * s11x + (1/2) * s19x
    have e5a02 : P.c5.a02 = 0 := by linear_combination (-1) * s1z + (3) * s9z + (-5/2) * s12x + (25/2) * s14x + (-25/2) * s16x + (1/2) * s17z
    have e5a11 : P.c5.a11 = 0 := by linear_combination (-1) * s3y + (1/2) * s11y + (1/2) * s19y
    have e5a12 : P.c5.a12 = 0 := by linear_combination (-1) * s2y + (3) * s10y + (-5/2) * s11z + (125/8) * s13z + (-75/8) * s14x + (-125/6) * s15z + (50/3) * s16x + (1/2) * s18y
    have e5a22 : P.c5.a22 = 0 := by linear_combination (-1) * s2z + (3) * s10z + (-5/2) * s12z + (25/2) * s14z + (-25/2) * s16z + (1/2) * s18z
    refine ⟨P.c3.a11, poly3_ext ?_ ?_ ?_ ?_ ?_ ?_ h6 h7 h8 h9⟩ <;> apply Sym3.ext' <;>
      simp only [kQ0w, Z0, e0a00, e0a01, e0a02, e0a11, e0a12, e0a22, e1a00, e1a01, e1a02, e1a11, e1a12, e1a22, e2a00, e2a01, e2a02, e2a11, e2a12, e2a22, e3a00, e3a01, e3a02, e3a12, e3a22, e4a00, e4a01, e4a02, e4a11, e4a12, e4a22, e5a00, e5a01, e5a02, e5a11, e5a12, e5a22]
  · rintro ⟨κ, rfl⟩ t u0 u1 _ _ w
    ext <;> simp only [mv, piU, eval, ev, kQ0w, Z0, Mv0, Mv1, Mv2] <;> ring

end EulerRouteA
