# Erdős Problem #158 — Formalized Obstructions, Identities & Bridges

[Lean 4 CI (Erdos 158)](https://www.google.com/search?q=https%3A%2F%2Fgithub.com%2Fiso-h%2Fproofs%2Factions%2Fworkflows%2Flean.yml)

> **Status: OPEN.** Erdős Problem #158 asks whether every infinite $B_2[2]$ set $A \subset \mathbb{N}$ satisfies $\liminf_{N \to \infty} A(N)/\sqrt{N} = 0$ (equivalently, whether $A(N) \ge \varepsilon\sqrt{N}$ for all $N$ is impossible). That main conjecture remains **open**. This directory formally verifies structural obstructions, exact identities, projective lifts, greedy lower bounds, and a finite $S_2$-energy bridge in Lean 4 (`v4.38.0-rc2` / Mathlib `v4.38.0-rc2`).

## Lean 4 Modules

| Module | Status | Contents |
|---|---|---|
| `Defs.lean` | **CI Green** | Shared module: `Erdos158.two_mul_choose_two`, `Erdos158.Z` (`sumReps`, `IsB2g`, `IsB22`, `IsSidon`, `prodSet`), and `Erdos158.N` (`diffCount`, `sumCount`, `diagSums`, `IsB22`, `IsSidon`). |
| `Erdos158Fibers.lean` | **CI Green** | Theorems 1–4 and the Twin-Spike Proposition: Rectangle–Difference Identity, 1-Deletion Sidon Fiber, Product Multi-Spike Obstruction ($mB + H$), and Sharp Heavy-Difference Saturation Bound. |
| `Erdos158Extensions.lean` | **CI Green** | Theorems 5–7 & 9: Finite-Union Thickness core, exact Sidon partition number $\chi_{\mathrm{Sidon}}(mB + H) = h$, single-scale O'Bryant blow-up, and `product_multi_spike_sidon_subset_ub`. |
| `Erdos158BandsAndL4.lean` | **CI Green** | Theorem 10 & Fourier $L^4$–Fiber Identity: fresh dyadic band budget, decoupling for $4(N_1 + 1) \le N_2$, $\sum r_+(n)^2 + 4U_1 + 3|A| = 4|A|^2$, and the exact additive energy $E(mB + H)$. |
| `Erdos158Duality.lean` | **CI Green** | Theorems 11–12 & 3-Fiber Overlap Identity: triple duality $\sum \binom{r_d^{\mathrm{cross}}}{2} = \sum r_{d'}(A_1) r_{d'}(A_2) = \sum \binom{r_+^{\mathrm{cross}}(n)}{2}$, complementary-spectrum dichotomy, and the $\varepsilon^4 X$ wall. |
| `Erdos158Projective.lean` | **CI Green** | Quadratic pencil projective lift (`quadPencilLift_isB22`; 1,767+ lines, CI-verified after fixing line 1767 `trivial` proof term). |
| `Erdos158Greedy.lean` | Added on `main` | Generalized Stöhr lower bound for inclusion-maximal / greedy $B_2[g]$ sets: $2g(N - |A|) \le |A|(|A| + 1)^2$, plus the $g = 1$ Stöhr Sidon corollary and unboundedness form. |
| `Erdos158Thm13.lean` | Theorem 13 (`S_2`-energy bridge) | Standalone (`import Mathlib`) proof of $\sum_{d \in D} r(d)(r(d) - 1) \le 4|S_2(A)|$ and $3\,\max(0, E_{\mathrm{num}}(A, N) - N(N - 1))^2 \le 8N(N - 1)(2N - 1)|S_2(A)|$, i.e. $E_{\mathrm{pair}}(N)/N \le 1 + \frac{4}{\sqrt{3}}\sqrt{|S_2(A)|/N}$. |

## Python Verification Scripts

The following local stress-test and numerical verification scripts accompany the Lean modules in `erdos-158/`:

- `verify_erdos_158.py`
- `erdos_158_multiscale.py`
- `erdos_158_cross_scale.py`
- `erdos_158_saturation_verify.py`
- `erdos_158_theorem5_verify.py`
- `erdos_158_thm6_thm7.py`

## Empirical Greedy $B_2[g]$ Scaling Summary ($N = 2^{21} = 2{,}097{,}152$)

| $g$ | Predicted $\alpha_g = \frac{g}{2g+1}$ | Observed $\alpha$ | $|A|$ | $|S_g|$ | $|S_g| \cdot |A| / N$ | Open % |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0.3333 | 0.362 | 500 | 16,741 | 3.991 | 33.03% |
| 2 | 0.4000 | 0.415 | 1,187 | 5,253 | 2.973 | 57.30% |
| 3 | 0.4286 | 0.434 | 1,804 | 2,615 | 2.249 | 70.60% |

The deterministic lower bound $|A| = \Omega((gN)^{1/3})$ is proved in `Erdos158Greedy.lean`; establishing the stronger exponent $\alpha_g = g/(2g + 1)$ deterministically beyond $g = 1$ remains open.

## Related Literature

- **K. O'Bryant (Jul 2026):** *Part I — Infinite $g$-Golomb rulers* (`arXiv:2606.28651`) and *Part II — Infinite $B_h$-sets for even $h$* (`arXiv:2607.23795`).
- **J. Pliego (Dec 2026):** Probabilistic existence of $B_2[g]$ sequences satisfying $|A \cap [1, X]| \ge C_g X^{g/(2g+1)}$ (`arXiv:2405.04154`).

## Build & CI

GitHub Actions (`.github/workflows/lean.yml`) pins Lean `v4.38.0-rc2` via `erdos-158/lean-toolchain` and Mathlib `v4.38.0-rc2` via `erdos-158/lakefile.toml`. The workflow:

- Triggers only on changes to `erdos-158/**/*.lean`, `erdos-158/lakefile.toml`, `erdos-158/lake-manifest.json`, `erdos-158/lean-toolchain`, or `.github/workflows/lean.yml` (so README and Python edits skip CI).
- Uses split `actions/cache/restore@v4` + `actions/cache/save@v4` caches for `~/.elan`, `~/.cache/mathlib` (saved with `if: always()` on miss), and `erdos-158/.lake` (saved on `if: success()` on miss).
- Auto-discovers every `*.lean` file in `erdos-158/` and builds them with `lake build`.

## Local Build

```bash
cd erdos-158
lake exe cache get
lake build
```

## License

Licensed under the Apache License, Version 2.0 (`LICENSE` at repository root).

Copyright 2026 W. Isaac O'Hern
