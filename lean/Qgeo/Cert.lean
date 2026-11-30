import Qgeo.Checker

/-!
# The two bisection certificates, checked by the kernel

`decide +kernel` makes the kernel evaluate the `Bool`-valued checkers of `Qgeo/Checker.lean` in
exact rational arithmetic. No `native_decide`, no extra axiom.

* `certB1`: B1, `g ∈ [0, 99/100]`.
* `certB2p`: B2', `h ∈ [1, 8]`.

A Python mirror of the same algorithm (`sim/simB1log.py`, `sim/simB2p.py`) gives 519 and 103
cells; the theorems only say that the bisections return `true`.
-/

namespace Qgeo

theorem certB1 : bisect okB1 30 0 (99 / 100) = true := by decide +kernel

theorem certB2p : bisect okB2p 30 1 8 = true := by decide +kernel

end Qgeo
