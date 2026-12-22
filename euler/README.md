# A square root law for real three band (Euler) models

Proof material for the paper "Ideal quantum geometry versus band gap for real three band Euler models: a square root law" (Muhammet Can Erganis, December 2026). It is a companion of the Chern band paper in the root of this repository.

## The result

Take a real symmetric 3 by 3 Bloch Hamiltonian on the square lattice with hopping range d, whose bottom band is isolated and whose bottom eigenvector covers the sphere once. Let T_E be the relative excess of the integrated quantum metric of the bottom band over its topological lower bound, and r_E the smallest direct gap divided by the total band width. Then

$$T_E \;\ge\; \frac{c}{d^{2}}\,\sqrt{r_E}$$

with a universal constant c > 0. The exponent 1/2 and the order 1/d² cannot be improved. For complex two band Chern models the same question gives a law that is linear in the gap ratio.

At hopping range one the class is empty: no such model exists.

## What it rests on

1. The proofs were written and refereed by AI models. No human has read them.
2. The step from small T_E to closeness to a standard bubble is cited: either from a theorem of Rupflin and Woodward ([arXiv:2603.25361](https://arxiv.org/abs/2603.25361)), whose statement was checked and whose proof was not read, or from a model written proposition in `../proofs/proof_rigidity.md`.
3. The upper bound uses the 31/48 family of the Chern paper.
4. The constant c is not explicit in the uniform bound. In the asymptotic bound it is about 1.2e-5, far from the value 31/48 that the family gives at range two.
5. Lean 4 checks parts of the argument, not the main theorems. The exact list is in Section 9 of the paper and in [lean/README.md](lean/README.md).

## Contents

| Folder | What |
|---|---|
| `paper/` | LaTeX source and the PDF, [main.pdf](paper/main.pdf). |
| `proofs/` | `E_proof.md`, the full proof note with its review record. The source arguments it was assembled from: `out_astra_bridge.md`, `out_astra_m2.md`, `out_neon_hunt.md`, `out_neon_m2.md`. `rw_check.md` compares the cited theorem of Rupflin and Woodward with the estimate used here. |
| `referee_reports/` | Reports of the four AI referee rounds. |
| `code/` | Numerical and symbolic checks with their saved outputs. The local search and its commands: [E3_SEARCH.md](code/E3_SEARCH.md). |
| `lean/` | Eleven Lean 4 files, the files that test their hypotheses, the control files that must fail, and the build outputs. |

`out_astra_bridge.md`, `out_astra_m2.md`, `out_astra_referee.md`, `out_ref3_astra.md` and `out_ref4_astra.md` were written in Turkish and are given in an English translation made by an AI model. The other reports are the model outputs as they were.

If you find an error, or know a reference that already contains this result, please [open an issue](https://github.com/canerganis/chern-band-ideality/issues).
