# Erdős Problem #1103 — Unconditional Infinite $(\log N)^2 \log\log N$ Proof

**Status:** Verified Lean 4 (`v4.38.0-rc2` / Mathlib `v4.38.0-rc2`) formalization with **zero `sorry`s** and standard axioms only (`[propext, Classical.choice, Quot.sound]`), across **15 modules** (~7,983 lines) and **55 axiom-audited theorems** in [`Verify.lean`](Verify.lean).

## Main Result

[`Erdos1103.erdos_1103_logSq_logLog`](Erdos1103/InfiniteLogSqLogLog.lean) proves unconditionally that there exists a strictly increasing infinite sequence $f : \mathbb{N} \to \mathbb{N}$ whose pairwise sums (including diagonal sums $2 f(i)$) are all squarefree, satisfying:

1. **Density lower bound (`AsymptoticLogSqLogLog`):** $|f(\mathbb{N}) \cap [0, N]| \ge c (\log N)^2 \log\log N$ for all sufficiently large $N$.
2. **Inverse growth upper bound (`SubExpSqrtDivLogGrowth`):** $f(j) \le \exp\!\left(C \sqrt{j / \log j}\right)$ for all $j \ge 2$.

An earlier unconditional $(\log N)^2$ bound (`erdos_1103_unconditional`) is also proved via the greedy Brun–CRT step in [`Erdos1103/StepProof.lean`](Erdos1103/StepProof.lean).

## Modules

| Module | Contents |
|---|---|
| `Erdos1103/Defs.lean` | Core definitions (`HasSquarefreeSums`, `HasSquarefreeSumsSeq`, `BadPrime`, `AsymptoticLogSq`, `SubExpSqrtGrowth`) and insertion helper. |
| `Erdos1103/SmallPrimes.lean` | Mod-4 congruence guard for $p = 2$ and small-prime safe pool (`smallSafePool`). |
| `Erdos1103/BrunSieve.lean` | Alternating binomial identities and finite Brun upper/lower sieve bounds. |
| `Erdos1103/AnalyticBounds.lean` | `PrimeBounds` interface ($\vartheta(z) \le 2z$, $\pi(z) = o(z)$, $\sum_{z < p \le W} p^{-2} \le C_1/(z \log z)$), discharged unconditionally by `primeBounds_proved`. |
| `Erdos1103/GreedyStep.lean` | Average Brun bounds, divisibility-tail counts, and mod-$p^2$ residue bounds. |
| `Erdos1103/CRTCounting.lean` | Exact prime-square CRT residue counting and safe-pool density estimates. |
| `Erdos1103/BrunEstimates.lean` | Elementary symmetric polynomial bounds, Brun tail bounds, and Band 1 & Band 2 estimates. |
| `Erdos1103/Main.lean` | Inductive sequence builder (`chainStep`, `chainSeq`) and equivalence between sub-exponential growth and $(\log N)^2$ density. |
| `Erdos1103/StepProof.lean` | Discharges `StepExists` (`stepExists_proved`) and proves `erdos_1103_unconditional` for $(\log N)^2$. |
| `Erdos1103/HalfSets.lean` | Complement-free half-sets mod $p^2$ (`HalfChoice`, `inHalfSet`), Rademacher characters (`chi`), finite Walsh variance, $\Delta^2$ identity, and König's lemma (`konig_pi`). |
| `Erdos1103/BonferroniZero.lean` | Prime-square CRT lift, Stirling tail bound, AP Bonferroni approximation, and $\Delta^2$ upper bound. |
| `Erdos1103/APVariance.lean` | Doubling log-scale schedule ($L_m = 2^m L_0$), 4-piece AP variance bound, Markov inequality, and `exists_eternal_good_config`. |
| `Erdos1103/EpochPool.lean` | Half-set counts, CRT partition, and exact Brun main term over the epoch pool. |
| `Erdos1103/EpochStep.lean` | `EpochInv` invariant, shell history bounds, Brun step, `epoch_add_one`, and `epoch_fill`. |
| `Erdos1103/InfiniteLogSqLogLog.lean` | Monotone epoch chaining (`chainEpoch`), strictly increasing enumeration (`enumSet`), and `erdos_1103_logSq_logLog`. |

## Layout

```text
erdos-1103/
├── lakefile.toml
├── lean-toolchain
├── Erdos1103.lean          # Barrel module importing all 15 submodules
├── Verify.lean             # #print axioms audit for 55 public theorems
└── Erdos1103/              # Proof modules
```

## Build & Verify

```bash
cd erdos-1103
lake exe cache get
lake build
lake env lean Verify.lean
```

## License

Licensed under the Apache License, Version 2.0 ([`LICENSE`](../LICENSE) at repository root).
