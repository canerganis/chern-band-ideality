# Ideal or widely gapped. Not both.

**A trade-off law for lattice Chern bands, found and proved by AI models in three days. Not yet checked by a human expert.**

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24627516.svg)](https://doi.org/10.5281/zenodo.24627516)

![Distance from an ideal band against band gap over bandwidth](assets/cover.png)

$$T \;\ge\; \frac{2}{\pi d^{2}} \times \frac{\text{band gap}}{\text{bandwidth}}$$

T is how far a band is from ideal (Landau level like), d is how far the particles hop. For nearest and diagonal neighbours the best possible constant is exactly **31/48**.

The paper is 97 pages, about 50 of them proofs. Read it on [Valency Hub](https://hub.valency.io/works/W_nuyt5nq3) or [Zenodo](https://doi.org/10.5281/zenodo.24627516) (DOI 10.5281/zenodo.24627516). There is a [short version on X](https://x.com/ErganisCan/status/2126742588199944365).

## What this is

I am a materials engineer. I ran an experiment: hand an open problem in flat band physics to AI models and see whether they can find a result and prove it.

Claude wrote the proofs, the code and the paper. GPT and Gemini refereed every proof with one instruction: assume it is wrong. I chose the problem, set the rules and decided what to keep.

This repository is the full record: the LaTeX source, the proof files, about 80 scripts with their saved outputs, and every referee report next to the prompt it was given.

## What came out

Setting: tight binding models with short range hopping and all orbitals at one site, bands with Chern number ±1.

| | Result | Status |
|---|---|---|
| 1 | **The law.** For two orbitals per site, T ≥ (2/πd²) × gap/bandwidth as the gap ratio becomes small. A band cannot be both ideal and widely gapped. | proved |
| 2 | **The exact constant.** For range one the best constant is 31/48, 1.4 percent above the general bound. | proved, with a computer certificate in exact rational arithmetic |
| 3 | **The loophole.** A band in the middle of the spectrum escapes: an explicit three orbital model has T ≈ 16 × (gap/bandwidth)². Every band obeys a square law bound, so the exponent two is optimal. | proved |
| 4 | **No loophole at the edges.** The lowest and highest bands stay on a linear law for any number of orbitals. | proved, the hardest proof here |
| 5 | **A second trade-off.** T × (1 + σ²) ≥ 2/3 in the limit of small T, with σ² the relative variance of the Berry curvature. Nearly ideal and evenly curved cannot both hold. | proved |
| 6 | **Interacting particles.** Bosons at half filling with contact repulsion form a Laughlin like state in these bands. Fermions at one third filling do not. | numerics, small clusters |

"Proved" means a complete written proof is in the appendices of the paper and AI referees have read it. It does not mean a mathematician has.

## What the AI got wrong, and what happened next

This is the part of the experiment I find most interesting.

1. **It withdrew its own claim.** An early version announced a single power law for the many body energy. Its own follow up tests contradicted that and the claim was removed. See [notes/many_body.md](notes/many_body.md).
2. **It found prior work against itself.** The two band case of the rigidity theorems is already in Rupflin and Woodward, [arXiv:2603.25361](https://arxiv.org/abs/2603.25361). The paper says so and claims only three or more bands as new.
3. **The referees found real gaps.** A hypothesis missing from two corollaries, with a counterexample: [referee_reports/codex_high_referee_app_unconditional.md](referee_reports/codex_high_referee_app_unconditional.md). A wrong norm in a resolvent bound, found independently by both referees: [referee_reports/agy_referee_app_rigidity.md](referee_reports/agy_referee_app_rigidity.md). All were repaired. No main theorem changed its conclusion or its constants, and one gained a hypothesis it was missing.

The prompts the referees were given are in [referee_reports/prompts/](referee_reports/prompts/).

## Limits

1. No human expert has checked the proofs. I am not a geometric analyst and cannot vouch for them myself. Models refereeing models is not peer review.
2. No experiment has tested any of this.
3. The law is for orbitals that sit at one site and for small gap ratio. Moiré materials have displaced orbitals and are outside it.
4. Several constants come from compactness arguments and are not explicit.
5. The repairs made after the last referee round were each made in one pass and have not been reread.

**If you find an error, or know a reference that already contains one of these results, please [open an issue](https://github.com/canerganis/chern-band-ideality/issues).** That is the outcome this repository exists for.

## Where to start

| If you have | Read |
|---|---|
| 2 minutes | this page |
| 10 minutes | the two page summary for readers who know harmonic maps, second file on the [Zenodo record](https://doi.org/10.5281/zenodo.24627516). It says where an error is most likely. |
| an hour | Sections 1 to 7 of the [paper](https://hub.valency.io/works/W_nuyt5nq3), then one referee report |
| a terminal | `cd code` then `python cert_kappa1.py`, the certificate behind 31/48. It runs in about a second. |

## Where it could matter

Lattices where hopping is short range by construction: cold atoms in optical lattices, photonic lattices, superconducting qubit arrays. Two design rules follow. Put the target band in the middle of the spectrum, not at the bottom. And place the orbitals at different positions in the unit cell, which relaxes the trade-off by a factor of roughly 700 to 1000 ([notes/generalisations.md](notes/generalisations.md)).

## Contents

| Folder | What |
|---|---|
| `paper/` | LaTeX source of the paper and of the two page summary. The PDF is on Valency and Zenodo. `CHECK_REPORT.md` is an earlier claim by claim check of the main text against the proof files. |
| `proofs/` | The Markdown proof files the appendices were transcribed from, with their review records. |
| `referee_reports/` | AI referee reports and the prompts they were given, unedited apart from the removal of local file paths. |
| `code/` | Python scripts, their saved outputs (`out_*.txt`) and saved model parameters (`*.npy`, `*.pt`, `*.json`). |
| `notes/` | Working notes and the project log. |

Which text is authoritative: the appendices of the paper. The last referee round found gaps that were repaired there only, so the files in `proofs/` still contain them. `notes/project_log.md`, `notes/generalisations.md`, `notes/three_band.md`, `proofs/proof.md` and two early referee reports were written in Turkish and are given here in English translation, with formulas and numbers unchanged.

## Reproducing

Python 3.12 with numpy, scipy, torch, numba, sympy. Run from `code/`. Everything runs on a CPU, most scripts in minutes.

```
python exact_J.py            # the integral 31 pi/96, exact rational arithmetic
python cert_kappa1.py        # certificate for the range one constant 31/48
python check_proof.py        # numerical checks of the steps of the first proof file
python three_band.py         # three band family, T/r^2
python rigidity_check.py all # checks for the bubble scale bound
python q1_check.py three 0.4,0.2,0.1,0.05
python fci_boson_run.py two 3 4 6 1.4,1.0,0.7,0.5      # projected boson spectra
python fci_boson_full.py two 3 4 6 1.0 4,16 h0         # without projection
python fci_boson_full_pes.py two 3 4 6 3 1.0 4         # entanglement counting
```

## Who did what

Muhammet Can Erganis: choice of problem, rules, direction, decisions. Claude (Anthropic; Fable 5.2 as lead, with Opus and Sonnet agents): proofs, code, numerics, text. GPT 6.2 Astra (OpenAI, through Codex) and Gemini 4 Neon (Google): hostile referees of the proof files and of the appendices.

## Cite

```
@misc{erganis2026ideal,
  author = {Erganis, Muhammet Can},
  title  = {Ideal quantum geometry versus band gap in finite range Chern bands with orbitals at the same position},
  year   = {2026},
  doi    = {10.5281/zenodo.24627516},
  note   = {Draft. Proofs produced and refereed by AI models; not yet read by a human expert.}
}
```

## Licence

The paper is published on Zenodo under CC BY 4.0. No licence has been chosen yet for the code and the other files in this repository; until one is added, all rights are reserved for those. Reading, checking and citing are welcome.

## Contact

Muhammet Can Erganis, https://github.com/canerganis
