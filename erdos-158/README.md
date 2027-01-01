# Erdős Problem #158 — Formal Verification & Obstruction Atlas

**Status:** Erdős Problem #158 ($\liminf_{N \to \infty} A(N)/\sqrt{N} = 0$ for infinite $B_2[2]$ sets) remains **open**. This repository is frozen at a verified milestone documenting a zero-`sorry` Lean 4 obstruction atlas, explicit single-scale counterexamples, and an empirical/theoretical map of the exact wall blocking both proof (Track A) and disproof (Track B).

## 1. Verified Lean 4 Formalization (`v4.38.0-rc2` / Mathlib)

* **Scope:** 12 core modules, 198 declared non-private theorems, **121 axiom-checked in `Verify.lean`** (`[propext, Classical.choice, Quot.sound]` only, **zero `sorry`s**).
* **Core Verified Pillars:**
  * **Short-$S_2$ Energy Bridge (`Erdos158Thm13.lean`):** Links short-difference pair energy $E_{\mathrm{pair}}$ to saturated sums `shortSatSums` via `rect_pairs_le_four_mul_rectSums` and `theorem13_short_s2_energy_bridge`.
  * **1-Deletion-Sidon Fibers & Cube Locks (`Erdos158Fibers.lean`, `Erdos158Cubes.lean`):** Proves `fiber_collision_forces_4ap`, Hilbert 3-cube exclusion (`theorem24_no_hilbert_3cube`), and the direct excess-charging chain.
  * **Multi-Scale & Algebraic Obstructions (`Erdos158MultiScale.lean`, `Erdos158Projective.lean`, `Erdos158Cremona.lean`):** Formally rules out bounded-jitter product templates (`multi_window_jitter_density_cap`), Singer-product lifts (Theorem 23), and Cremona/projective escapes.

## 2. Single-Scale Counterexamples ($P_1 \cup P_2$ & $2S \cup (2S+1)$)

Empirical audits (`scripts/erdos_158_frontier_probes.py`) establish two sharp single-scale witnesses that refute linear ($U^2$) Fourier and fiber-multiplicity inverse dichotomies:

* **$P_1 \cup P_2$ in $\mathbb{Z}/2\mathbb{Z} \times \mathbb{F}_p^2$ ($p > 3$):**
  $$P_1 \cup P_2 = \{(0, x, x^2)\} \cup \{(1, x, 2x^2)\}$$
  Strictly $B_2[2]$ with $|A| = 2p = \sqrt{2X}$, $|S_2|/X \to 3/8$, uniformly bounded difference fibers $\max_{d \neq 0} |F_d| \le 4$, and optimal Gauss-sum flatness $\|\widehat{1_A}\|_\infty \le \sqrt{2|A|}$. Its cancellation lives at the quadratic ($U^3$) level on $S_2$, not on $A$.
* **Carry-free lift to $\mathbb{N} \cap [0, 4p^2)$:** Preserves $B_2[2]$, $|A| = \sqrt{X}$, $|S_2| \approx X/12$, and $\max_{d \ge 1} |F_d| = 4$ (acquiring only a carry-guard Fourier spike at $\xi = p$).
* **$2S \cup (2S + 1)$ (Bose–Chowla Sidon $S$):** In $\mathbb{Z}/(2M)\mathbb{Z}$, the $(1 + e^{-\pi i \xi / M})$ factor cancels the mod-2 bias identically, achieving $|A| \approx \sqrt{2X}$, $|S_2|/X \to 1/3$, and $\|\widehat{1_A}\|_\infty = \sqrt{2|A|}$ (while concentrating on $|F_1| = p + 1$).

## 3. Structural & Empirical Findings (`Cr3` & Class I)

* **`Cr3` + `S1 x Cr2` Dominance:** Across a dyadic split $A_0 \sqcup A_1$, over **85%** of cross-scale 6-tuple violations in $A_{\mathrm{rand}}$ ($p_n = c/(2\sqrt{n})$)—and over **90%** in unpruned stitched $P_1 \cup P_2$ lifts (`scripts/erdos_158_p1p2_cr3_audit.py`)—occur in `Cr3` ($r_{A_0 + A_1}(s) \ge 3$) and `S1 x Cr2`, rather than $(A_0 + A_1) \cap S_2(A_0)$.
* **Class I Non-Convex Invariant ($\langle w_M, 1_{S_2^{\mathrm{far}}}\rangle = 0$):** Short pairs of span $< M$ cannot hit saturated sums whose two representations both have span $\ge M$. This is the one tested invariant that simultaneously recovers Erdős's $\log M$ divergence and strictly separates $B_2[2]$ (`0`) from $A_{\mathrm{rand}}$ (`12,423` at $X = 16{,}384, M = 512$, `scripts/erdos_158_three_frontiers.py`). However, diffuse $B_2[2]$ sets satisfy it across thousands of flat Fourier modes with no low-rank spectral or modular bias.

## 4. The Exact Open-Problem Boundary

* **Track A (Proof of $\liminf A(N)/\sqrt{N} = 0$):** Below $c = \sqrt{8/\pi} \approx 1.596$, $A_{\mathrm{rand}}$ matches $L^2/L^4$ energy, bipartite fiber-graph counts, Bohr-set localization ($\sqrt{\alpha}$ barrier), Shearer/KL pair-sum entropy ($O(m)$ cancellation), and unit-disk Abel generating functions. Resolving the conjecture requires a genuinely new multi-scale $L^\infty$ tool.
* **Track B (Disproof / Counterexample):** Every tested construction family stalls at or below $N^{\sqrt{6}-2} \approx N^{0.4495}$:
  * Greedy, random nibbles, Achlioptas anti-saturation, and adaptive Bohr dodging: $N^{2/5}(\log N)^{1/5}$.
  * Greedy, prime-filtered, mod-sieved, and multi-residue subsets of $\{k^2\}$: $N^{2/5}(\log N)^{-2/5}$ (Selberg–Delange $M_3 \asymp K^2(\log K)^3$).
  * Stitched $P_1 \cup P_2$ epochs and varying-template unbounded jitter: decay under cross-epoch `Cr3` pruning.
  * Cilleruelo prime-log encodings and non-epoch $\mathbb{F}_q((t))$ / $p$-adic / adèlic embeddings: $\le N^{\sqrt{6}-2}$ (or $\le N^{1/3}$ / zero-divisor failure).

## 5. Reproducibility

```bash
lake build
python3 scripts/erdos_158_frontier_probes.py
python3 scripts/erdos_158_limb1_audit.py
python3 scripts/erdos_158_trackb_squares_primelog.py
python3 scripts/erdos_158_three_frontiers.py
python3 scripts/erdos_158_p1p2_cr3_audit.py
