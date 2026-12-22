# The local search behind the last row of the table of finite gap ratios

Values from this search are numerical and are not used in any proof.

**Objective.** `e3_feasible.py` minimises `T_E + 300 max(0, 1 - r_E/r0)^2` over the Fourier coefficients of a real symmetric 3x3 model of range `d` on an `L x L` grid. `T_E` is the combination `(4 g(1) - g(2))/3` of eigenvector overlaps at one and two grid steps. Optimiser: PyTorch Adam, default moment parameters. No random numbers.

**Start.** `-h h^T` of the two band family with parameter `b`, plus `split * max|h|^2 * diag(0, 0.3, 0.7)`. The default of `split` is `2e-3`.

**Control.** Every 25 steps the degree and the gap ratio are computed on the grid. If the degree is not +1 or -1, or `r_E < 0.9 r0`, the run goes back to the last accepted point and halves the step size. A value is recorded only if `r_E >= 0.99 r0`. The run stops after `steps` steps or when the step size is below `1e-7`. There is no convergence criterion.

**Runs.** Usage: `python e3_feasible.py d r0 L steps b lr split`. Torch on a CPU, at most 13 minutes a run.

| command arguments | log | best `T_E/sqrt(r_E)` on the search grid |
|---|---|---|
| `2 0.04 96 10000 0.34375 5e-5` | `out_e3_r0.04.txt` | 0.5129 |
| `2 0.01 96 8000 0.0 5e-5` | `out_e3_r0.01.txt`, first part | 0.6814 |
| `2 0.01 96 8000 0.34375 5e-5` | `out_e3_r0.01.txt`, second part | 0.5729 |
| `2 0.01 192 10000 0.34375 5e-5` | `out_e3_r0.01_L192.txt` | 0.5704 |
| `2 0.0025 128 10000 0.34375 5e-5` | `out_e3_r0.0025.txt` | 0.6246 |
| `2 0.0025 128 10000 0.34375 3e-4 1e-5` | `out_e3_r0.0025_fam.txt` | 0.6276 |
| `2 0.000625 192 10000 0.34375 5e-5` | `out_e3_r0.000625.txt` | none, started outside the class, stopped after 225 steps |
| `2 0.000625 192 10000 0.34375 5e-5 1e-4` | `out_e3_r0.000625_s.txt` | 0.6418 |
| `2 0.000625 192 10000 0.34375 3e-4 2e-6` | `out_e3_r0.000625_fam.txt` | 0.6449 |

On 23 December 2026 the start line of all nine runs, and the line of step 200 of the first, second, third and fifth, were computed again with these arguments and agree with the logs.

**The two listed models** (`e3_best_models.json`). `r0.04` is the last point of its run. `r0.01` was made from the last point of the `L=192` run by

    python e3_polish.py e3_ckpt_d2_r0.01_b0.34375.pt 0.01 96 50 5e-5 e3_best_r0.01.pt

The objective has the additional term `3 max(0, r_E/r0 - 1)^2 T_E`, the step size falls linearly from `5e-5` to about zero in 50 seconds, and the best point with `r_E >= 0.99 r0` is kept. The run is limited by time, so it cannot be repeated step by step. The stored coefficients are what the check uses.

**Check of the two models.** `python e3_certify.py e3_best_models.json r0.04 2048` and `... r0.01 1024`, outputs `out_e3_certify_*.txt`. `max_turn_rad` is the angle `theta = K h / (sqrt(2) g)` of the paper, a bound for the turn of the eigenvector between the centre of a grid cell and any point of that cell.
