# Ideal quantum geometry versus band gap in finite range Chern bands

Draft, 28 November 2026. The proofs have not been read by an independent human expert.

This repository holds the code, the saved outputs, the source proof files and the referee reports for the paper "Ideal quantum geometry versus band gap in finite range Chern bands with orbitals at the same position" (M. C. Erganis, draft). Paper: https://hub.valency.io/works/W_nuyt5nq3 (Valency Hub) and https://doi.org/10.5281/zenodo.24627516 (Zenodo, same PDF). Its LaTeX source is in `paper/`.

## What is claimed

Tight binding models on the square lattice with all orbitals at one position and hopping range d. For an isolated band with Chern number of modulus one, T is the violation of the trace condition (T = 0 would be an ideal band), D the band gap, W the total spectral width, r = D/W.

1. Two bands: along every sequence with r to 0, liminf T/r is at least 2/(pi d^2). For d = 1 the best constant is exactly 31/48. The lower bound for d = 1 uses a computer certificate in exact rational arithmetic.
2. A band in the middle of the spectrum escapes the linear law: an explicit three orbital nearest neighbour family has T about 16.3 r^2.
3. For every number of bands N: T is at least c_N times the square of the bubble scale, so T is at least a constant times r^2/d^2 for every such band, and the exponent two is optimal.
4. The lowest and highest band obey the linear law T >= c(N, d) r for every N. The proof goes through an L^2 rigidity estimate for degree one maps from the torus to CP^(N-1).
5. T (1 + sigma_F^2) is bounded below, with asymptotic constant 2/3, where sigma_F^2 is the relative variance of the Berry curvature.
6. Numerics, small clusters: bosons at half filling with on site repulsion form a Laughlin like state in these bands, also without band projection.

For N = 2 the rigidity statements in items 3 and 4 are contained in Theorem 1.1 of Rupflin and Woodward, arXiv:2603.25361. What is believed to be new there is N >= 3.

## How it was done, and what that means for you

The author chose the problem and the standards and directed the work. The mathematics, code and text were produced by AI systems: Claude (Anthropic) wrote the proofs, the scripts and the paper; GPT 6.2 Astra (OpenAI, through Codex) and Gemini 4 Neon (Google) refereed the proofs with the instruction to assume they are wrong. Their reports are in [referee_reports/](referee_reports/), unedited apart from the removal of local file paths.

No mathematician has read the proofs. The author is not a specialist in geometric analysis. Errors are possible. If you find one, or know a reference that already contains one of these results, please open an issue.

## Contents

| Folder | What |
|---|---|
| `paper/` | LaTeX source of the paper and of the two page summary (no PDF here). `CHECK_REPORT.md` is an earlier claim by claim check of the main text against the proof files. |
| `proofs/` | The Markdown proof files the appendices were transcribed from, with their review records. |
| `referee_reports/` | AI referee reports and the prompts they were given. |
| `code/` | Python scripts, their saved outputs (`out_*.txt`) and saved model parameters (`*.npy`, `*.pt`, `*.json`). |
| `notes/` | Working notes and the project log. `project_log.md`, `generalisations.md`, `three_band.md`, `proofs/proof.md` and two early referee reports were written in Turkish and are given here in English translation; formulas and numbers are unchanged. |

Which text is authoritative: the appendices of the paper. The last referee round found gaps that were repaired there only; the files in `proofs/` still contain them (for example a missing hypothesis r to 0 in two corollaries, and the case a = 0 in the proof of the general lattice theorem).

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

## Licence

The paper is published on Zenodo under CC BY 4.0. No licence has been chosen yet for the code and the other files in this repository; until one is added, all rights are reserved for those. Reading, checking and citing are welcome.

## Contact

Muhammet Can Erganis, https://github.com/canerganis
