import Qgeo.Torus
import Qgeo.PropJ

/-!
# Bridge: the two definitions of `J` at `A = 1/2` agree

`Qgeo/Torus.lean` defines `Jint A b` for the whole family `p_A`; `Qgeo/PropJDefs.lean` defines
`PropJ.J b` for `p = p_{1/2}` only. Both use the same `∂_z` (slice `deriv`), the same `q_b` and the
same square, and `p_{1/2} = p` is a ring identity, so `Jint (1/2) b = PropJ.J b`.

With the bridge, Proposition 3.2 (`prop:J`) has two independent Lean proofs:
* `PropJ.propJ`: direct, explicit antiderivatives at `A = 1/2`, no holomorphy;
* `Qgeo.J_half`: computation on `1/2 < A < 1` and the identity theorem (`TorusMain.lean`).
`J_half_via_propJ` restates `J_half` through the first proof.
-/

noncomputable section

namespace Qgeo

theorem pA_half_eq_p (x y : ℝ) : pA (1 / 2) x y = PropJ.p x y := by
  unfold pA PropJ.p; ring

theorem Jint_half_eq_J (b : ℝ) : Jint (1 / 2) b = PropJ.J b := by
  have hF : (fun x y => qb b x y / ((pA (1 / 2) x y : ℝ) : ℂ))
      = fun x y => PropJ.q b x y / ((PropJ.p x y : ℝ) : ℂ) := by
    funext x y
    rw [pA_half_eq_p]
    unfold qb PropJ.q
    rfl
  unfold Jint Jdens PropJ.J
  rw [hF]
  unfold Qgeo.dz PropJ.dz Qgeo.square PropJ.square
  rfl

/-- Proposition 3.2 for the torus definition, obtained from the direct proof `PropJ.propJ`. -/
theorem J_half_via_propJ (b : ℝ) :
    Jint (1 / 2) b / Real.pi = 23 / 40 - 22 / 15 * b + 32 / 15 * b ^ 2 := by
  rw [Jint_half_eq_J]
  exact PropJ.propJ b

end Qgeo

#print axioms Qgeo.Jint_half_eq_J
#print axioms Qgeo.J_half_via_propJ
