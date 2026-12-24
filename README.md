# 3 days, 3 AI models, 1 open physics problem. They came back with a new law and the number 31/48.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24627515.svg)](https://doi.org/10.5281/zenodo.24627515)

![Distance from an ideal band against band gap over bandwidth](assets/cover.png)

I'm a materials engineer. I ran an experiment: hand an open physics problem to AI and see whether it can discover something and prove it.

Claude did the mathematics. GPT and Gemini were the referees, with one instruction: assume it is wrong.

Three days later I had a law that several hundred searches and about fifty papers did not turn up, a 97 page proof, and one strange number: 31/48.

This repository is the full record: the LaTeX source of the paper, the proof files, about 80 scripts with their saved outputs, the AI referee reports with the prompts of the final rounds, and a Lean 4 proof of the constant 31/48. The paper is on [Valency Hub](https://hub.valency.io/works/W_nuyt5nq3) and [Zenodo](https://doi.org/10.5281/zenodo.24627515), and there is a [short version on X](https://x.com/ErganisCan/status/2126742588199944365).

A second paper asks the same question for real three band models and finds a steeper price. Chern bands pay in proportion to the gap ratio; Euler bands pay its square root. The exponent 1/2 and the inverse square dependence on hopping range cannot be improved, and at range one no such model exists at all. The proofs were written and refereed by AI models and no human has read them. See [euler/](euler/).

## The result in one line

$$T \;\ge\; \frac{2}{\pi d^{2}} \times \frac{\text{band gap}}{\text{bandwidth}}$$

A lattice with short range hopping cannot have a band that is both ideal and widely gapped. T is the distance of the band from ideal, d is how far the particles hop.

An ideal band makes electrons behave as if they sat in a huge magnetic field, with no magnet. It is the route to fractional quantum Hall states at zero field, seen in twisted MoTe2 in 2023, and everyone wants bands closer to it. This law says what that costs: every step toward ideal is paid for in band gap.

For hopping to nearest and diagonal neighbours the best possible constant is known exactly. 31/48. Not 0.65. Exactly 31/48, proved with exact computer algebra and an inequality that can now be checked by hand.

Everything computational behind 31/48 is also proved in Lean 4 with Mathlib, starting from the integral over the torus, so they no longer rest on trust in any AI or person. No `sorry`, no `native_decide`, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. See [lean/](lean/). Lean also proves that the one parameter family of profiles is enough (Lemma appK:sym), that a cubic term in the profile is excluded (Lemma appK:cubic) and the value π/2 of the case A = 0. Together: for every normalised range one profile pair the reduced bound is at least 31/48, with one hypothesis at A = 0 that comes from the bubble analysis. What Lean does not check: Proposition appK:R, the bubble steps of Lemma appK:A0 and the reduction from the band problem; these use the sequence of maps and its bubble, for which Mathlib has no theory.

Version 5 adds a form of the law without d (Corollary 3.8). Along a subsequence, liminf T·ã/min|h| ≥ A_cell/π, where ã is the curvature at the zero of the limit profile and A_cell is the area of the unit cell. It contains no new mathematics: it is the sentence of Theorem U that begins with "Moreover", in the general lattice form of the proof of Theorem U′, and the lattice enters only through A_cell. Lean checks the chain of constants that leads to it, conditional on the steps of the proof that stay on paper (the bubble, Stokes on a cut domain, Lemma appU:degzero, uniform convergence at the bubble), and for the aligned case, to which the proof in the paper reduces the others. It is not a Lean proof of the corollary. Lean also proves the Bernstein bound behind the factor d²/2. See [lean/RANGEFREE_STATUS.md](lean/RANGEFREE_STATUS.md).

The Lean folder also has 56 modules written on 14 December 2026, see [lean/BATCH3_STATUS.md](lean/BATCH3_STATUS.md). They check explicit constants, finite dimensional lemmas and steps of deduction of the paper. Some lemmas are proved with the paper's own hypotheses, for example the gradient bound for an isolated lowest or highest band (`lowest_band` and `highest_band` in `lean/Qgeo/ExtremalBand.lean`). Other files prove only that a conclusion follows from analytic inputs, which they take as hypotheses. None of this is a Lean proof of a theorem of the paper about bands: the Chern number, the excess T as an integral over the torus and the bubble analysis are not formalised.

## What the AI did that I did not expect

1. **It withdrew its own claim.** Early on it announced a power law for the energy of interacting particles. Its own follow up tests contradicted that, and it took the claim back. See [notes/many_body.md](notes/many_body.md).
2. **It found prior work against itself.** Part of its hardest theorem turned out to be already published this year (Rupflin and Woodward, [arXiv:2603.25361](https://arxiv.org/abs/2603.25361)). The paper says so and claims only what is new.
3. **It lost arguments to the other models.** The referees found real gaps: a missing hypothesis with a counterexample ([report](referee_reports/codex_high_referee_app_unconditional.md)), a division by something that can be zero, a wrong norm that both referees caught independently ([report](referee_reports/agy_referee_app_rigidity.md)). All were repaired, and no main result changed its conclusion.

All 21 referee reports are in [referee_reports/](referee_reports/). The prompts of the final rounds, which cover 16 of them, are in [referee_reports/prompts/](referee_reports/prompts/). The prompts of the five earliest reports were not saved.

## All findings

Setting: tight binding models with short range hopping and all orbitals at one site, bands with Chern number ±1.

| | Result | How it is supported |
|---|---|---|
| 1 | **The law.** For two orbitals per site, T ≥ (2/πd²) × gap/bandwidth as the gap ratio becomes small. | written proof |
| 2 | **The exact constant.** For range one the best constant is 31/48, 1.4 percent above the general bound. | written proof; its two computer assisted steps and the final inequality (proved by hand since version 4) are also proved in Lean 4 from the torus integral |
| 3 | **The loophole.** A band in the middle of the spectrum escapes: an explicit three orbital model has T ≈ 16 × (gap/bandwidth)². Every band obeys a square law bound, so the exponent two is optimal. | written proof |
| 4 | **No loophole at the edges.** The lowest and highest bands stay on a linear law for any number of orbitals. | written proof, the hardest one here |
| 5 | **A second trade-off.** T × (1 + σ²) ≥ 2/3 in the limit of small T, with σ² the relative variance of the Berry curvature. Nearly ideal and evenly curved cannot both hold. | written proof |
| 6 | **Interacting particles.** Bosons at half filling with contact repulsion have a gapped pair of ground states in every band tried, with the Laughlin counting in the two orbital family, where it was checked. Fermions at one third filling show no such state. | simulations on small clusters |
| 7 | **The same law without d.** Along a subsequence, T × (curvature at the zero) / min\|h\| has liminf at least A_cell/π. A restatement of result 1 in other units, not a new theorem. | written proof; the chain of constants is checked in Lean, conditional on named steps of the proof |

## Where it could matter

Cold atoms in optical lattices, photonic lattices, superconducting qubit arrays. Hopping there is short range by construction, so the law applies as is.

Two design rules follow. Put the target band in the middle of the spectrum, not at the bottom. And place the orbitals at different positions in the unit cell, which relaxes the trade-off by a factor of roughly 700 to 1000 ([notes/generalisations.md](notes/generalisations.md)).

## Limits

1. No human expert has checked the proofs. I am not a geometric analyst and cannot vouch for them myself. The parts checked by a machine are the computation behind 31/48, two lemmas of its reduction, and the chain of constants of the d free form with its Bernstein step, conditional on named steps of the paper's proof, and the constants, lemmas and deduction steps listed in [lean/BATCH3_STATUS.md](lean/BATCH3_STATUS.md); the bubble analysis and the rest of the paper are not.
2. No experiment has tested any of it.
3. The law is for orbitals that sit at one site and for small gap ratio, and the formula above is for two orbitals per site. Moiré materials, MoTe2 included, have displaced orbitals and are outside it.
4. The interacting results are simulations on small clusters.

If you find an error, or know a reference that already contains one of these results, please [open an issue](https://github.com/canerganis/chern-band-ideality/issues).

## Where to start

| If you have | Read |
|---|---|
| 2 minutes | this page |
| 10 minutes | the two page summary for readers who know harmonic maps, second file on the [Zenodo record](https://doi.org/10.5281/zenodo.24627515). It says where an error is most likely. |
| an hour | Sections 1 to 7 of the [paper](https://hub.valency.io/works/W_nuyt5nq3), then one referee report |
| a terminal | `cd code` then `python check_kappa_hand_exact.py`, the exact checks of the hand proof of the inequality behind 31/48, or `python cert_kappa1.py`, the older interval certificate. Each runs in seconds. |
| Lean 4 | `cd lean`, `lake exe cache get`, `lake build`. The statement is in `lean/Qgeo/Main.lean`, the definitions in `lean/Qgeo/Defs.lean`, about 50 lines together. |

## Contents

| Folder | What |
|---|---|
| `paper/` | LaTeX source of the paper and of the two page summary, and the PDF of version 5, [main.pdf](paper/main.pdf). Zenodo has the same file ([10.5281/zenodo.25596199](https://doi.org/10.5281/zenodo.25596199)). `CHECK_REPORT.md` is an earlier claim by claim check of the main text against the proof files. |
| `proofs/` | The Markdown proof files the appendices were transcribed from, with their review records. |
| `referee_reports/` | AI referee reports and the prompts they were given, unedited apart from the removal of local file paths. |
| `code/` | Python scripts, their saved outputs (`out_*.txt`) and saved model parameters (`*.npy`, `*.pt`, `*.json`). |
| `notes/` | Working notes and the project log. |
| `lean/` | Lean 4 and Mathlib proof of the computation behind 31/48 from the torus integral (Lemma appK:closed, Proposition 3.2 and Proposition 5 of Appendix K) of Lemmas appK:sym and appK:cubic, the conditional chain of the d free form with the Bernstein bound, and the 56 modules of 14 December 2026, with `STATUS.md`, `PROPJ_STATUS.md`, `SYM_STATUS.md`, `RANGEFREE_STATUS.md`, `BERNSTEIN_STATUS.md` and `BATCH3_STATUS.md` describing what is proved and where it departs from the paper and the Python certificate. |
| `euler/` | The second paper, on real three band (Euler) models: LaTeX source, proof note, AI referee reports, scripts and Lean files. |

Which text is authoritative: the appendices of the paper. The last referee round found gaps that were repaired there only, so the files in `proofs/` still contain them. `notes/project_log.md`, `notes/generalisations.md`, `notes/three_band.md`, `proofs/proof.md` and two early referee reports were written in Turkish and are given here in English translation, with formulas and numbers unchanged.

## Reproducing

Python 3.12 with numpy, scipy, torch, numba, sympy. Run from `code/`. Everything runs on a CPU, most scripts in minutes.

```
python exact_J.py            # the integral 31 pi/96, exact rational arithmetic
python check_kappa_hand_exact.py  # exact checks of the hand proof behind 31/48
python cert_kappa1.py        # older interval certificate for the same inequality
python check_proof.py        # numerical checks of the steps of the first proof file
python three_band.py         # three band family, T/r^2
python rigidity_check.py all # checks for the bubble scale bound
python q1_check.py three 0.4,0.2,0.1,0.05
python fci_boson_run.py two 3 4 6 1.4,1.0,0.7,0.5      # projected boson spectra
python fci_boson_full.py two 3 4 6 1.0 4,16 h0         # without projection
python fci_boson_full_pes.py two 3 4 6 3 1.0 4         # entanglement counting
```

## Cite

```
@misc{erganis2026ideal,
  author = {Erganis, Muhammet Can},
  title  = {Ideal quantum geometry versus band gap in finite range Chern bands with orbitals at the same position},
  year   = {2026},
  doi    = {10.5281/zenodo.24627515}
}
```

## Acknowledgements

Muhammet Can Erganis chose the problem, set the rules, directed the work and decided what to keep. Claude (Anthropic; Fable 5.2 as lead, with Opus and Sonnet agents) wrote the proofs, the code, the numerics and the text. GPT 6.2 Astra (OpenAI, through Codex) and Gemini 4 Neon (Google) acted as hostile referees of the proof files and of the appendices. Claude (Opus) wrote the Lean formalization, which the Lean kernel checked. The proofs have not yet been read by an independent human expert, and the repairs made after the last referee round have not been reread.

## Licence

The code (`code/`, `lean/`, `euler/code/`, `euler/lean/`) is released under the MIT License, see [LICENSE](LICENSE). The paper and the other text (`paper/`, `proofs/`, `notes/`, `referee_reports/`, `assets/`, and `paper/`, `proofs/`, `referee_reports/` in `euler/`) are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), the licence of the paper on Zenodo.

## Contact

Muhammet Can Erganis, https://github.com/canerganis
