# lean_e: Lean checks for candidate E (Lemma L, Corollaries 7.1 and 7.2, Lemmas 4.1, 4.2 and 4.4 of Route A with their integrals, the first sentence of Lemma 4.3)

All files import Mathlib (pinned in `../../lean/lake-manifest.json` of this repository, Lean 4.36.0), some also the earlier files of this folder. They were compiled on Google Colab, never on this computer. Every main theorem uses only the axioms `propext`, `Classical.choice`, `Quot.sound`.

| File | Content | Check | Output |
| --- | --- | --- | --- |
| `EulerLemmaL.lean` | `lemmaL_line`: Lemma L on a line, limit `e₃` | `lake build` clean, standard axioms, sha256 `e676423c…4da5b5` | `out_lake_build.txt` |
| `control_wrong_D0.lean` | same file with a wrong matrix in the example | fails as it should | `out_control_wrong_D0.txt` |
| `EulerRange1.lean` | `lemmaL_line_gen` (any unit limit), `range1_antipode`, `range1_antipode_all` (`H(x) = A + cos x B + sin x C`: `n(x) ≠ -n(π)`) | `lake build` clean, standard axioms, sha256 `7c6e7de6…8c8144` | `out_range1_lake.txt` (first attempt with one error: `out_range1_check1.txt`) |
| `EulerRange1Check.lean` | the hypotheses of `range1_antipode_all` hold together for `diag(1, 2, 0)`, `n = e₃` | compiles, no errors or warnings | `out_range1_nonvacuity.txt` |
| `EulerPlane.lean` | `lemmaL_line_cubic` (cubic on a line, any unit limit), `lemmaL_plane` (Lemma L and Corollary 7.1: total degree ≤ 3 on ℝ², limit `v` along the cocompact filter, `n ≠ -v` everywhere) | `lake build` clean, standard axioms, sha256 `34be3d60…eb0284e` | `out_plane_lake.txt` (whole chain with the rebuilt dependencies: `out_plane_chain.txt`) |
| `EulerPlaneCheck.lean` | the hypotheses of `lemmaL_plane` hold together for the constant `diag(1, 2, 0)`, `n = e₃` | compiles, no errors or warnings | `out_plane_nonvacuity.txt` |
| `EulerRouteA.lean` | E_proof 2.4 and 4.1 to 4.4: frame `(m, s, v)`, identity (4.0), `R_decomp`, the coefficients `G_i`, `K_i`, `lemma41` (7510, hence `C₁₄ = 8000`), `lemma42` (`C₁₅ = 6000`), `lemma43_kernel` (`𝒰(P) = 0` iff `P = κQ₀`), `lemma44_i`, `lemma44_ii` (pointwise). The coefficient bounds that (U) and (T) give are named hypotheses `hG`, `hK` | `lake build` clean, standard axioms, sha256 `40cf74b7…1d8008` | `out_routeA_lake.txt`, chain `out_routeA_prep.txt` |
| `EulerRouteACheck.lean` | the hypotheses of `lemma41`, `lemma42` hold together for `e₁e₃ᵀ + e₃e₁ᵀ`; `𝒰(Q₀) = 0`; Lemma 4.4 applied to `M = I` | compiles, no errors or warnings | `out_routeA_nonvacuity.txt` |
| `control_RouteA.lean`, `control_RouteA43.lean` | ten changed statements of `EulerRouteA` with the same proofs; wrong sign in `Q₀` | fail (11 and 2 errors, every control theorem fails) | `out_routeA_control.txt`, `out_routeA43_control.txt` |
| `EulerGram.lean` | (U) in Gram form: `q_i² ≤ γ_n² qᵀG_nq`, `γ₄² = 192`, `γ₆² = 6480`, `γ₇² = 29400`, sharp | `lake build` clean, standard axioms, sha256 `6fba903c…d00b912a` | `out_gram_lake.txt` |
| `control_Gram.lean` | each `γ_n²` lowered by one | fails at exactly the three extremal indices | `out_gram_control.txt` |
| `EulerDeg4.lean` | Degree 4 wraps: `−hhᵀ` meets every hypothesis of `lemmaL_plane` except the degree bound and `m(0) = −e₃`; so `lemmaL_plane` with degree ≤ 4 is false | `lake build` clean, standard axioms, sha256 `2916b5d1…dd7` | `out_deg4_lake.txt` |
| `control_Deg4.lean` | wrong eigenvalue, wrong limit, one wrong coefficient | fails (5 errors) | `out_deg4_control.txt` |
| `EulerHomotopy.lean` | straight line homotopy on `S²` valued maps; `cor72_homotopy` (Corollary 7.2: homotopy from `n` to `(x, y) ↦ n(π, y)`, periodic at every stage); `lemmaL_null_homotopy` (Lemma L: homotopy from `n` to the constant limit, uniform at infinity) | `lake build` clean, standard axioms, sha256 `44364f1d…2c` | `out_homotopy_lake.txt` |
| `EulerHomotopyCheck.lean` | both homotopy theorems applied to `diag(1, 2, 0)`; `nrm2_pos` without `a ≠ −b` is false | compiles, no errors or warnings | `out_homotopy_nonvacuity.txt` |
| `control_Homotopy.lean` | hypothesis dropped, wrong end maps | fails (3 errors) | `out_homotopy_control.txt` |
| `EulerMomentTrig.lean` | imports `EulerGram`. `moment`: `∫₋₁¹ tᵏ|t| dt = 2/(k+2)` (even `k`), `0` (odd); `integral_sq_poly`: `∫ q²|t| dt = gramForm n q`, so with `EulerGram` this is (U); `TP q f` (degree `≤ q` trigonometric polynomial, encoded as `f(θ)e^{iqθ} = p(e^{iθ})`, `deg p ≤ 2q`), `parseval`, `TP.sq_le` = (T) for every `q`, `T_classical` (classical form), `T_sharp`, `T_2q_false`; `rayMean F = (1/2π)∫₀^{2π}∫₋₁¹ F θ t |t| dt dθ` | `lake build` clean, standard axioms, sha256 `266fb81c…11b7` | `out_momenttrig_lake.txt` |
| `EulerRouteAInt.lean` | imports `EulerRouteA`, `EulerMomentTrig`. `ptG_S`, `ptG_R`, `ptK_R` (`G² ≤ 16S²`, `G² ≤ 16|R|²`, `K² ≤ 4|R|²` for `|t| ≤ 1`); `tp_Gc`, `tp_Gc2`, `tp_Kc2` (θ degree `≤ 5`, `≤ 4`, `≤ 4`); `rho2 P`, `sigma2 P` (ray coordinate integrals of `|R(P)|²`, `S(P)²`); `hG_of_rho`, `hK_of_rho`, `hG_of_sigma` (the hypotheses `hG`, `hK` of `lemma41`, `lemma42`, proved); `lemma41_int`, `lemma41_C14_int`, `lemma42_int` (Lemmas 4.1 and 4.2 with no coefficient hypotheses); `lemma44_i_int`, `lemma44_ii_int` and `_sqrt` forms (Lemma 4.4 integrated, `M`, `n` continuous on ℝ²). Its header still says the disc identification is "Not here"; it is in the next two files (header left as built, to keep the sha) | `lake build` clean, standard axioms, sha256 `7f3bea1e…4a18` | `out_routeAInt_lake.txt` |
| `EulerRayDisc.lean` | `rayMean_eq_disc`: for continuous `F` on ℝ², the ray coordinate mean equals `(1/π)∫_{|z|<1} F dz` (E_proof 2.4) | `lake build` clean, standard axioms, sha256 `94ec0ea2…848c2a` | `out_raydisc_lake.txt` |
| `EulerRayDiscNorms.lean` | `rho2_eq_disc` (`ϱ² = (1/π)∫_{B₁}|R(P)|² dz`), `rayMean_RsqF_eq_disc` (`‖R(M)‖₂²`), `rayMean_DsqF_eq_disc` (`η²`). Not for `σ` and `‖S(M)‖₂`: `S²` need not be continuous at `z = 0` | `lake build` clean, standard axioms, sha256 `398d8cc0…6b0582` | `out_raydiscnorms_lake.txt` |
| `EulerRouteAIntCheck.lean` | Lemmas 4.1, 4.2 end to end applied to `e₁e₃ᵀ + e₃e₁ᵀ`; `ϱ² > 0` and `σ² > 0` for it (so no junk zero integral); `ϱ(Q₀) = 0`; Lemma 4.4 integrated applied to `M = I`, `n = e₁`; nine changed statements proved false | compiles, no errors or warnings | `out_routeAInt_nonvacuity.txt` |
| `EulerRayDiscCheck.lean` | `rayMean 1 = 1` (through `moment 0`), `∫_{B₁} 1 dz = π`, the identity with `1/(2π)` is false | compiles, no errors or warnings | `out_raydisc_check.txt` |
| `control_RouteAInt.lean` | 22 changed statements with the original proofs: nine proved false in the check files, five false by a hand argument only (three θ degree bounds, rechecked by the session lead; two `1/(2π)` norm identities), eight only lower a constant or factor | fails (22 errors, one per control theorem) | `out_routeAInt_control.txt` |

Two working reports of the 16 December rounds, the generator scripts of the sympy certificates (`gen/`, `gen2/`) and the raw machine outputs are not included; Lean checks the certificates themselves.


Not in Lean: map degree (Mathlib has none for maps `T² → S²` or `S² → S²`), so the "degree 0" conclusions of Lemma L and Corollary 7.2 and "degree −1" in Degree 4 wraps are not; the continuous extension of the Lemma L homotopy to `S²` (Lean has the uniform limit); the identification of `σ = ‖S(P)‖₂` and `‖S(M)‖₂` with the disc norm (in Lean these are ray coordinate integrals; `S²` need not be continuous at `z = 0`), so Lemma 4.2 and Lemma 4.4 (ii) are checked in ray coordinates only; the continuity of `M` and `n` on ℝ² assumed in the integrated Lemma 4.4; the second sentence of Lemma 4.3 (constant `C_K`); Proposition 4.5, Bernstein's inequality (B) of 2.3, Theorem M, Theorems A and B as a whole (the map level step has no Mathlib infrastructure). Statements and scope: `../proofs/E_proof.md` Sections 4 and 7, items C10 to C14.

Rebuild: the files import each other as `Qgeo.Euler...`, so they are compiled inside the Lean project of this repository. Copy the eleven main files (`EulerLemmaL`, `EulerRange1`, `EulerPlane`, `EulerRouteA`, `EulerGram`, `EulerDeg4`, `EulerHomotopy`, `EulerMomentTrig`, `EulerRouteAInt`, `EulerRayDisc`, `EulerRayDiscNorms`) from `euler/lean/` to `lean/Qgeo/`, then:

```
cd lean
lake exe cache get
lake build Qgeo.EulerRange1 Qgeo.EulerPlane Qgeo.EulerRouteA Qgeo.EulerGram Qgeo.EulerDeg4 Qgeo.EulerHomotopy Qgeo.EulerRouteAInt Qgeo.EulerRayDiscNorms
lake env lean ../euler/lean/EulerRouteAIntCheck.lean
lake env lean ../euler/lean/control_RouteAInt.lean
```

These commands follow from the module names and have not been run in this folder layout. The last two lines are examples: every `*Check.lean` file must compile, every `control_*.lean` file must fail. The saved outputs `out_*.txt` come from a Google Colab machine, where the same files were compiled under the same module names by a small script that is not included.
