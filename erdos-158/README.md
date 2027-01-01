# Erdős Problem #158 — Formalized Obstructions, Identities & Bridges

[Lean 4 CI (Erdos 158)](https://github.com/iso-h/proofs/actions/workflows/lean.yml)

> **Status: OPEN.** Erdős Problem #158 asks whether every infinite $B_2[2]$ set $A \subset \mathbb{N}$ satisfies $\liminf_{N \to \infty} A(N)/\sqrt{N} = 0$ (equivalently, whether $A(N) \ge \varepsilon\sqrt{N}$ for all $N$ is impossible). That main conjecture remains **open**. This directory formally verifies structural obstructions, exact identities, projective/Cremona lifts, greedy lower bounds, cube/graph locks, and a finite $S_2$-energy bridge in Lean 4 (`v4.38.0-rc2` / Mathlib `v4.38.0-rc2`).

## Lean 4 Modules

All 12 proof modules share canonical definitions via `Defs.lean`, compile from a single root barrel (`Erdos158.lean`), and pass an automated `#print axioms` gate (`Verify.lean`: **118 public theorems verified**, zero `sorryAx`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

| Module | Status | Contents |
|---|---|---|
| `Defs.lean` | **CI Green** | Shared core: `Erdos158` arithmetic helpers (`two_mul_choose_two`, `two_mul_le_sq_add_sq`, `mul_add_eq_mul_add_iff`), `Erdos158.Z` (`sumReps`, `IsB2g`, `IsB22`, `IsSidon`, `prodSet`), `Erdos158.N` (`diffCount`, `sumCount`, `diagSums`, `IsB22`, `IsSidon`, `unorderedSumReps`, `fiber`, `crossSumReps`, `CrossB22`, `strictPairs`, `posDiffs`, `prodSet`), `Erdos158.N.Unordered` (`IsB22`, `IsSidon`, `diffCount`), and 5 ordered ↔ unordered bridge theorems. |
| `Erdos158Fibers.lean` | **CI Green** | Theorems 1–4 and the Twin-Spike Proposition: Rectangle–Difference Identity, 1-Deletion Sidon Fiber, Product Multi-Spike Obstruction ($mB + H$), and Sharp Heavy-Difference Saturation Bound. |
| `Erdos158Extensions.lean` | **CI Green** | Theorems 5–7 & 9: Finite-Union Thickness core, exact Sidon partition number $\chi_{\mathrm{Sidon}}(mB + H) = h$, single-scale O'Bryant blow-up, and `product_multi_spike_sidon_subset_ub`. |
| `Erdos158BandsAndL4.lean` | **CI Green** | Theorem 10 & Fourier $L^4$–Fiber Identity: fresh dyadic band budget, decoupling for $4(N_1 + 1) \le N_2$, $\sum r_+(n)^2 + 4U_1 + 3|A| = 4|A|^2$, and the exact additive energy $E(mB + H)$. |
| `Erdos158Duality.lean` | **CI Green** | Theorems 11–12 & 3-Fiber Overlap Identity: triple duality $\sum \binom{r_d^{\mathrm{cross}}}{2} = \sum r_{d'}(A_1) r_{d'}(A_2) = \sum \binom{r_+^{\mathrm{cross}}(n)}{2}$, complementary-spectrum dichotomy, and the $\varepsilon^4 X$ wall. |
| `Erdos158Greedy.lean` | **CI Green** | Generalized Stöhr lower bound for inclusion-maximal / greedy $B_2[g]$ sets: $2g(N - |A|) \le |A|(|A| + 1)^2$, plus the $g = 1$ Stöhr Sidon corollary and unboundedness form. |
| `Erdos158Thm13.lean` | **CI Green** | Theorem 13 (`S_2`-energy bridge): $\sum_{d \in D} r(d)(r(d) - 1) \le 4|S_2(A)|$ and $3\,\max(0, E_{\mathrm{num}}(A, N) - N(N - 1))^2 \le 8N(N - 1)(2N - 1)|S_2(A)|$, i.e. $E_{\mathrm{pair}}(N)/N \le 1 + \frac{4}{\sqrt{3}}\sqrt{|S_2(A)|/N}$. |
| `Erdos158Locks.lean` | **CI Green** | Theorem 15 & structural locks: cherry-reflection bounds, box-fiber uniqueness, rectangle-subset lock, and $P_4$-free bipartite cardinality bound. |
| `Erdos158MultiScale.lean` | **CI Green** | Multi-scale harmonic $L^2$ block lower bound, linear-density $S_2$ lower bound, multi-window product locks and density cap, sheared modulus lock, and Sidon product collapse. |
| `Erdos158Projective.lean` | **CI Green** | Theorems 20, 21 & 23: projective/Singer variance collapse, quadratic pencil lift (`quadPencilLift_isB22`), $2 \times 2$ escape & $3 \times 2$ Legendre parity lock, and exact Singer-product self-sealing. |
| `Erdos158Cremona.lean` | **CI Green** | Theorem 22: Cremona–$\mathrm{PGL}(3, q)$ integer Sidon escape, empty collinear orbit 3, deterministic $\Omega(m^{1/3})$ alteration, and verified $q = 2$ native-Sidon witness. |
| `Erdos158Cubes.lean` | **CI Green** | Theorem 24: dyadic shell-pair partition, multiplicity-3 threshold identity, $\max r(d) \le 2$ saturation cap, triangle-free $G_a$, Hilbert 3-cube / punctured-cube locks, and $U_1$-conflict isolation. |
| `Erdos158.lean` | **CI Green** | Root umbrella barrel (`defaultTargets = ["Erdos158"]`) importing all 12 modules for single-command `lake build`. |
| `Verify.lean` | **CI Green** | Automated `#print axioms` audit over all 118 public theorems across the repository. |

## Theorem Index

| Result | Lean Module | Key Declarations | Companion Script (`scripts/`) |
|---|---|---|---|
| Ordered ↔ Unordered Bridges | `Defs.lean` | `diffCount_eq_unordered`, `IsSidon_iff_unordered`, `IsB22_iff_unordered` | — |
| Theorems 1–4 & Twin-Spike | `Erdos158Fibers.lean` | `rect_diff_identity`, `one_deletion_sidon_fiber`, `product_multi_spike_is_b22`, `heavy_diff_card_bound` | `verify_erdos_158.py`, `erdos_158_saturation_verify.py` |
| Theorems 5–7 & 9 | `Erdos158Extensions.lean` | `union_sidon_shift_energy_le`, `product_multi_spike_sidon_partition_lb`, `product_multi_spike_epair_lb`, `product_multi_spike_sidon_subset_ub` | `erdos_158_theorem5_verify.py`, `erdos_158_thm6_thm7.py` |
| Theorem 10 & $L^4$–Fiber Identity | `Erdos158BandsAndL4.lean` | `fourier_L4_fiber_identity`, `b22_fourier_deficit_identity`, `theorem10_dyadic_band_budget`, `theorem10_fresh_dyadic_decoupling`, `prodSet_L4_sidon_closed_form` | `erdos_158_multiscale.py` |
| Theorems 11–12 & 3-Fiber Overlap | `Erdos158Duality.lean` | `theorem12_crossDiff_eq_shared`, `theorem12a_complementary_sidon_isB22`, `theorem12b_shared_diff_cap`, `three_fiber_overlap_identity` | `erdos_158_cross_scale.py` |
| Generalized Stöhr Greedy LB | `Erdos158Greedy.lean` | `generalized_stohr_greedy_b2g_lb`, `stohr_greedy_sidon_lb`, `greedy_b2g_unbounded` | `erdos_158_multiscale.py` |
| Theorem 13 ($S_2$-Energy Bridge) | `Erdos158Thm13.lean` | `theorem13_short_s2_energy_bridge`, `theorem13_s2_energy_bridge` | `erdos_158_cross_scale.py` |
| Theorem 15 & Cherry/Box Locks | `Erdos158Locks.lean` | `cherry_reflection_card_sum_le_four`, `box_fiber_card_le_one`, `theorem15_rect_subset_lock`, `p4_free_bipartite_card_le` | `erdos_158_blocking_audit.py` |
| Multi-Scale & Window Locks | `Erdos158MultiScale.lean` | `harmonic_l2_block_lb`, `linear_density_s2_lb`, `weighted_multi_window_product_lock`, `multi_window_product_density_cap`, `sidon_product_collapse` | `erdos_158_multiscale.py`, `erdos_158_cross_scale.py` |
| Theorems 20, 21 & 23 | `Erdos158Projective.lean` | `theorem20_singer_variance_collapse`, `quadPencilLift_isB22`, `theorem21_two_by_two_escape`, `theorem21_three_by_two_legendre_parity_lock`, `theorem23_nat_prod_self_sealing` | `erdos_158_proj_sidon.py` |
| Theorem 22 (Cremona Escape) | `Erdos158Cremona.lean` | `cremonaLift_crossB22`, `orbit3_collinear_collisions_empty`, `theorem22_cremona_sidon_extension`, `theorem22_witness_q2` | `erdos_158_cremona_pgl.py`, `erdos_158_proj_sidon.py` |
| Theorem 24 (Shells, Cubes, $G_{U_1}$) | `Erdos158Cubes.lean` | `theorem24_dyadic_shell_pair_partition`, `theorem24_mult3_threshold_identity`, `theorem24_rectGraph_triangle_free`, `theorem24_no_hilbert_3cube`, `theorem24_prod_isolated_in_u1_graph` | `erdos_158_blocking_audit.py`, `erdos_158_u1_forward_audit.py`, `erdos_158_high_sat_search.py` |

## Python Verification Scripts (`scripts/`)

All numerical verification and stress-test scripts live under `scripts/` (run from `erdos-158/`, e.g., `python3 scripts/verify_erdos_158.py`):

- `scripts/verify_erdos_158.py` — Independent adversarial stress-test for Theorems 1–2 and core fiber identities.
- `scripts/erdos_158_saturation_verify.py` — Verification of Theorem 3 (product multi-spike) and Theorem 4 (heavy-difference saturation bounds).
- `scripts/erdos_158_theorem5_verify.py` — Numerical checks for Theorem 5 (finite unions of Sidon sets and shifted-block energy).
- `scripts/erdos_158_thm6_thm7.py` — Checks for Theorem 6 ($\chi_{\mathrm{Sidon}}(mB + H) = h$) and Theorem 7 (O'Bryant block energy).
- `scripts/erdos_158_multiscale.py` — Multi-scale $B_2[2]$ construction and greedy scaling benchmarks.
- `scripts/erdos_158_cross_scale.py` — Cross-scale packing, 3-fiber scaling, and Theorem 13 audits.
- `scripts/erdos_158_proj_sidon.py` — Projective / cyclic-group 1-per-slice, Sidon, and $B_2[2]$ extension audits on Singer difference sets.
- `scripts/erdos_158_cremona_pgl.py` — Cremona–$\mathrm{PGL}(3, q)$ escape audit in $\mathbb{Z}$ for Priority 2 ($q \le 11$).
- `scripts/erdos_158_blocking_audit.py` — `(j, k)` rectangle matrix, exact `M_2(j)` partition check, per-shell blocking efficiency, and global third-order energy $E(S_2, A)$ up to $X = 262{,}144$.
- `scripts/erdos_158_u1_forward_audit.py` — Forward blocking split into `M1` / `M2a` (`G_{U_1}`) / `M2b` / `M3`, detrended inner-quarter compression, and adversarial `Comp-Spec Ep` / `U1-Min Greedy` baselines.
- `scripts/erdos_158_high_sat_search.py` — Multiplicity-3 identity verification, triangle-free $G_a$ checks, and simulated-annealing saturation/anti-corner stress tests.

## Empirical Greedy $B_2[g]$ Scaling Summary ($N = 2^{21} = 2{,}097{,}152$)

| $g$ | Predicted $\alpha_g = \frac{g}{2g+1}$ | Observed $\alpha$ | $|A|$ | $|S_g|$ | $|S_g| \cdot |A| / N$ | Open % |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0.3333 | 0.362 | 500 | 16,741 | 3.991 | 33.03% |
| 2 | 0.4000 | 0.415 | 1,187 | 5,253 | 2.973 | 57.30% |
| 3 | 0.4286 | 0.434 | 1,804 | 2,615 | 2.249 | 70.60% |

The deterministic lower bound $|A| = \Omega((gN)^{1/3})$ is proved in `Erdos158Greedy.lean`; establishing the stronger exponent $\alpha_g = g/(2g + 1)$ deterministically beyond $g = 1$ remains open.

## Detailed Notes (Theorems 22–24)

### Theorem 22 (Cremona–$\mathrm{PGL}(3, q)$ Integer Sidon Escape; `Erdos158Cremona.lean`)
Let $q$ be a prime power, $v = q^2 + q + 1$, $B_0 \subset \{0, \dots, v - 1\}$ a Singer difference set, and $A_1 = m_0 B_0 + B_0 \subset [0, m_0 v)$ with $m_0 \ge 2v$ (so $m = 2 m_0 v = 4v^2$ at $m_0 = 2v$).
1. **Full-Density Zero-Carry Cross-$B_2[2]$ Family (`cremonaLift_card`, `cremonaLift_crossB22`):** For every Singer collineation $\psi \in \mathrm{PGL}(3, q)$, the integer Cremona lift
   $$W_\psi^{\mathbb{Z}} := \{m_0 x + \psi(-x \bmod v) : 0 \le x < v\} \subset [0, m_0 v)$$
   satisfies $|W_\psi^{\mathbb{Z}}| = v = \frac{1}{2}\sqrt{m}$ and $\max_{s \in \mathbb{N}} r_{A_1 + W_\psi^{\mathbb{Z}}}(s) \le 2$. In particular, Theorem 20's $+M_B$ ceiling is sharp in the balanced case $p_0 = q_0$ without an internal $W + W$ constraint.
2. **Orbit 3 Empty (`orbit3_collinear_collisions_empty`, `orbit3_collinear_threeAP_empty`):** Because every Singer line is a translate of the modular Sidon set $B_0$, zero nontrivial 4-collisions and zero nontrivial 3-APs lie on a single Singer line. Averaging over $\mathrm{PGL}(3, q)$ gives $\mathbb{E}_\psi[C_2(W_\psi^{\mathbb{Z}})] = (\frac{1}{18} + O(q^{-1}))v^2$ (matching a uniformly random permutation).
3. **Unconditional $\Omega(m^{1/3})$ Integer Sidon Escape (`theorem22_sidon_alteration`, `theorem22_cremona_sidon_extension`):** Deterministic `powersetCard` alteration + deletion yields a strictly Sidon integer set $S \subseteq W_\psi^{\mathbb{Z}}$ with $\max_s r_{A_1 + S}(s) \le 2$ and $|S| = \Omega(v^{2/3}) = \Omega(m^{1/3})$, refuting the earlier $m^{1/4}\sqrt{\ln m}$ greedy-heuristic conjecture on Priority 2.
4. **Verified `q = 2` Native-Sidon Witness (`theorem22_witness_q2`):** $B_0 = \{0, 1, 5\} \bmod 7$, $\psi = [6, 2, 4, 0, 3, 1, 5]$, $W = \{6, 19, 29, 45, 56, 74, 86\} \subset [0, 98)$ has $|W| = 7$, `IsSidon W`, and `CrossB22 (14 B₀ + B₀) W`.
5. **Empirical Audit (`scripts/erdos_158_proj_sidon.py`, `scripts/erdos_158_cremona_pgl.py`, $q \le 11$):**
   - Exhaustive $\mathrm{PGL}(3, 2)$ ($168$ maps): $8$ natively full-density Sidon, $147$ natively $B_2[2]$.
   - Exhaustive $\mathrm{PGL}(3, 3)$ ($5{,}616$ maps): $0$ natively Sidon ($\min C_2 = 1$), $2{,}804$ natively full-density $B_2[2]$.
   - For $q \in \{7, 8, 9, 11\}$ ($v \in \{57, 73, 91, 133\}$): extracted Sidon subsets lock onto $\approx 2.5\,v^{2/3} = \Theta(m^{1/3})$ (`38, 43, 51, 67`), and extracted $B_2[2]$ subsets lock onto $\approx 2.17\,v^{4/5} = \Theta(m^{2/5})$ (`54, 67, 80, 110`).

### Theorem 23 (Exact Self-Sealing Theorem for Singer Products; `Erdos158Projective.lean` Section 3)
Let $H \subseteq G$ be a planar difference set of size $q_0 + 1$ ($q_0 \ge 1$, $|G| = q_0^2 + q_0 + 1$ odd) in a finite abelian group $G$, and let $(H + H)^{\mathrm{nd}} - H := \{h_1 + h_2 - h_3 : h_1, h_2, h_3 \in H,\, h_1 \ne h_2\}$.
1. **Exact Multiplier Characterization (`planar_not_mem_nondiagTriple_iff`, `planar_nondiagTriple_compl_card_le_one`):**
   $$r \notin (H + H)^{\mathrm{nd}} - H \iff 2H = H + r.$$
   Hence at most $1$ residue in $G$ can ever be uncovered (attained in characteristic $2$, e.g. $q_0 \in \{2, 4, 8\}$), and **0** residues are missed whenever $2$ is not a multiplier of $H$ (`planar_nondiagTriple_eq_univ_of_not_two_mult`, covering every odd prime power $q_0 \ge 3$).
2. **Product-Group & Integer Maximality Lock (`theorem23_group_self_sealing`, `theorem23_nat_prod_self_sealing`, `theorem23_nat_prod_self_sealing_zero_carry`):**
   Whenever $2$ is not a multiplier of $H$, every $(x, r) \notin B \times H$ with $x \in (B + B)^{\mathrm{nd}} - B$ forces $6 > 4$ ordered sum representations in $B \times H \cup \{(x, r)\}$; in $\mathbb{N}$, any $x \notin mB + H$ satisfying $x + (m b_3 + h_3) = (m b_1 + h_1) + (m b_2 + h_2)$ ($b_1 \ne b_2$, $h_1 \ne h_2$) forces $3 > 2$ unordered sum representations. In particular, maximal Singer products $vB + H$ are 100% self-sealing (`init_blocked = 100.0%`, `+0` backfillable integers at $X = 262{,}144$): their decaying Sidon prefix $B(n/v)$ cannot be repaired.
3. **Multi-Scale Frontier Audit (historical $X \in \{4096, 16384, 65536, 262144\}$ run; extended in `scripts/erdos_158_blocking_audit.py` and `scripts/erdos_158_u1_forward_audit.py`):**
   - No multi-scale uniform construction (`Epoch-ET`, `Epoch-QP`, `Epoch-Prod`, `TwinSpike`) beats `Greedy B_2[2]` (`c_min: 1.33 → 0.97`, `c_min √ln X: 3.83 → 3.43`), and every uniform architecture has `c_min √ln X` strictly decreasing.
   - Single-scale Diffuse Piece B witnesses (`mB + H`, `QP-Lift`) fail O'Bryant's mid-scale bound at $N \ge \sqrt{mX}$ via the valley law $E_{\mathrm{pair}}(N, X/N)/N \le \sqrt{mX}/N + 1$, and planting their tails onto uniform prefixes on $[0, X/4)$ loses $62\%$–$75\%$ of the tail to cross-sum cherry collisions even in $[X/2, X)$ where direct prefix blocking $S_2(A_0) - A_0$ is zero.

### Theorem 24 (Dyadic Shell-Pair Partition, Multiplicity-3 Threshold, Cube/$G_a$ Locks & $U_1$-Conflict Isolation; `Erdos158Cubes.lean`)
1. **Exact Shell-Pair Partition (`theorem24_shell_pair_partition`, `theorem24_dyadic_shell_pair_partition`):** Partitions $M_2(j) = \sum_{2^j \le d < 2^{j+1}} \binom{r(d)}{2}$ into 3-AP sums, diagonal/same-shell rectangles, and cross-shell rectangle pairs $(i, j)$ and $(j, k)$.
2. **Multiplicity-3 Threshold & Saturation Caps (`theorem24_mult3_threshold_identity`, `theorem24_max_diff_le_two_sat_cap`, `theorem24_max_diff_le_three_u1nd_eq`):** Establishes $\binom{|A|}{2} + N_1 = 2|U_1^{\mathrm{nd}}| + \sum_{r(d)\ge 3} r(d)(r(d)-2)$, the $\max_d r(d) \le 2$ ceiling ($8|S_2| \le |A|^2 + 3|A|$), and $|U_1^{\mathrm{nd}}| = N_1 + N_2$ when $\max_d r(d) \le 3$.
3. **Triangle-Free Rectangle Graph & Cube Locks (`theorem24_rectGraph_triangle_free`, `theorem24_no_hilbert_3cube`, `theorem24_punctured_cube_lock`):** Proves zero-degeneracy triangle-freeness of $G_a$, rules out non-degenerate Hilbert 3-cubes, and bounds `|(R + t) ∩ A| ≤ 2`.
4. **$U_1$-Conflict Independence & Product Isolation (`theorem24_u1_conflict_independent`, `theorem24_prod_zero_sum_overlap`, `theorem24_prod_isolated_in_u1_graph`):** Proves disjoint $B_2[2]$ extensions avoid M1 blocking and form independent sets in `U1Conflict`, with zero M1/$U_1$ degree for zero-carry Sidon products.

## Related Literature

- **K. O'Bryant (Jul 2026):** *Part I — Infinite $g$-Golomb rulers* (`arXiv:2606.28651`) and *Part II — Infinite $B_h$-sets for even $h$* (`arXiv:2607.23795`).
- **J. Pliego (Dec 2026):** Probabilistic existence of $B_2[g]$ sequences satisfying $|A \cap [1, X]| \ge C_g X^{g/(2g+1)}$ (`arXiv:2405.04154`).

## Build & CI

GitHub Actions (`.github/workflows/lean.yml`) pins Lean `v4.38.0-rc2` via `erdos-158/lean-toolchain` and Mathlib `v4.38.0-rc2` via `erdos-158/lakefile.toml`. The workflow:

- Triggers only on changes to `erdos-158/**/*.lean`, `erdos-158/lakefile.toml`, `erdos-158/lake-manifest.json`, `erdos-158/lean-toolchain`, or `.github/workflows/lean.yml` (so README and Python edits skip CI).
- Caches `~/.elan`, `.lake/packages` + `lake-manifest.json`, and `.lake/build` via `actions/cache@v4`.
- Verifies every proof module is imported by `Erdos158.lean`, runs `lake build`, and runs `lake env lean Verify.lean` to enforce zero `sorryAx` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Local Build & Axiom Verification

```bash
cd erdos-158
lake exe cache get
lake build
lake env lean Verify.lean
```

## License

Licensed under the Apache License, Version 2.0 (`LICENSE` at repository root).

Copyright 2026 W. Isaac O'Hern
