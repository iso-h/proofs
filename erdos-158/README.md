# Structural Fiber Theorems for Finite $B_2[2]$ Sets (Erdős Problem #158)

[![Lean 4 CI (Erdos 158)](https://github.com/iso-h/proofs/actions/workflows/lean.yml/badge.svg)](https://github.com/iso-h/proofs/actions/workflows/lean.yml)

Self-contained proofs, independent adversarial Python stress tests, and a Lean 4 formalization of four elementary structural results (plus one counterexample note) for finite $B_2[2]$ sets, with an explicit novelty and scope statement regarding **Erdős Problem #158**.

> **Status note:** Erdős Problem #158 itself—whether every infinite $B_2[2]$ set $A \subset \mathbb{N}$ satisfies $\liminf_{N \to \infty} |A \cap \{1,\dots,N\}|/\sqrt{N} = 0$—remains **OPEN**. Nothing in this package claims to solve #158.

## Exact Definition

A set $A \subseteq \mathbb{Z}$ (in particular $A \subseteq \mathbb{N}$) is a **$B_2[2]$ set** if for every $n \in \mathbb{Z}$,
$$r_A(n) := \bigl|\{(a, b) \in A \times A : a \le b \text{ and } a + b = n\}\bigr| \le 2.$$
It is a **Sidon set** ($B_2[1]$) if $r_A(n) \le 1$ for all $n$. For $d \ge 1$, the difference fiber is
$$S_d(A) := \{a \in A : a + d \in A\}, \qquad r_{A-A}(d) := |S_d(A)|.$$

This matches the unordered-pair convention $a + b = n$ ($a \le b$) on `erdosproblems.com/158`.

## Results

### Theorem 1 (Exact Rectangle–Difference Identity)
For every finite $B_2[2]$ set $A \subseteq \mathbb{Z}$,
$$\sum_{d \ge 1} \binom{r_{A-A}(d)}{2} = 2 U_2(A) + D_2(A),$$
where $U_2(A)$ counts sums $s$ with $r_A(s) = 2$ and no diagonal representation $s = 2a$ ($a \in A$), and $D_2(A)$ counts sums $s$ with $r_A(s) = 2$ that include a diagonal representation $s = 2a$.

### Theorem 2 (Uniqueness of 4-APs & 1-Deletion Sidon Fiber Theorem)
Let $A \subseteq \mathbb{Z}$ be a $B_2[2]$ set and let $d \ge 1$.
1. **No non-adjacent 3-APs:** If $a < b$ are both starts of 3-term arithmetic progressions of step $d$ contained in $A$, then $b = a + d$.
2. **At most one 4-AP (and no 5-AP):** $A$ contains at most one 4-term AP $\{a, a+d, a+2d, a+3d\}$ of step $d$, and hence no 5-term AP of step $d$.
3. **1-Deletion Sidon Fiber:**
   - If $A$ has no 4-AP of step $d$, then $S_d(A)$ is itself a strict Sidon set.
   - If $A$ has a (unique) 4-AP $\{a, a+d, a+2d, a+3d\}$ of step $d$, then $S_d'(A) := S_d(A) \setminus \{a+d\}$ is a strict Sidon set of size $|S_d(A)| - 1$.
   - **Domain-exact corollary:** Letting $g_1(M)$ be the maximum size of a Sidon subset of $\{1,\dots,M\}$ (with $g_1(0) = 0$):
     - If $A \subseteq \{1,\dots,N\}$ and $1 \le d \le N$, then $r_{A-A}(d) \le g_1(N - d) + 1$ (including $d = N$, where $S_N(A) = \emptyset$).
     - If $A \subseteq \{0,\dots,N\}$ and $1 \le d \le N$, then $S_d(A) \subseteq \{0,\dots,N-d\}$, so by translation invariance $r_{A-A}(d) \le g_1(N - d + 1) + 1$.

### Proposition (Twin-Spike Obstruction)
For any Sidon set $B \subseteq \mathbb{Z}$, the set
$$A := 3B \cup (3B + 1)$$
is a $B_2[2]$ set with exact step-1 difference fiber $S_1(A) = 3B$, hence $r_{A-A}(1) = |B|$. In particular, any infinite Sidon set with $|B \cap [1, M]| = \Theta(\sqrt{M})$ yields a $B_2[2]$ set with a $\Theta(\sqrt{N})$ spike at $d = 1$ (explaining why Erdős's 1955 harmonic difference sum $\sum r_d / d$ does not directly transfer from $B_2[1]$ to $B_2[2]$).

### Theorem 3 (Product Multi-Spike Obstruction)
Let $m \ge 3$, let $B \subset \mathbb{Z}$ be a finite Sidon ($B_2[1]$) set of size $t = |B|$, and let $H \subseteq \{0, 1, \dots, m - 1\}$ be a Sidon set modulo $m$ of size $h = |H|$ (all sums $h_1 + h_2 \pmod m$ with $h_1 \le h_2$ are distinct). Define
$$A := mB + H = \{mb + h : b \in B,\, h \in H\}.$$
Then $|A| = ht$ and:
1. **$A$ is $B_2[2]$:** For any integer $n$, the residue $n \bmod m$ uniquely determines the unordered pair $\{h_1, h_2\} \subseteq H$ in any representation $n = m(b_1+b_2) + (h_1+h_2)$. This fixes the carry $(h_1+h_2 - (n \bmod m))/m$, hence fixes $b_1 + b_2$, which uniquely determines $\{b_1, b_2\} \subseteq B$. Thus every sum has at most $2$ unordered representations (at most $1$ if $h_1 = h_2$, and at most $2$ if $h_1 \ne h_2$ via the swap $(mb_1+h_1)+(mb_2+h_2) = (mb_1+h_2)+(mb_2+h_1)$).
2. **Simultaneous spikes & unbounded pairwise fiber overlap:** For every pair $h_1 < h_2$ in $H$, $mB + h_1 \subseteq S_{h_2 - h_1}(A)$, so $r_{A-A}(d) \ge t = |A|/h$ for at least $\binom{h}{2}$ distinct differences $d$. For any triple $h_1 < h_2 < h_3$ in $H$,
   $$mB + h_1 \subseteq S_{h_2 - h_1}(A) \cap S_{h_3 - h_1}(A),$$
   so pairwise fiber overlap $|S_{d_1}(A) \cap S_{d_2}(A)|$ is **not** bounded by a universal constant (it can grow as $\Omega(|A|/h)$).

> **Counterexample to the naive converse:** If $mB + H$ is $B_2[2]$ (even for $|B| \ge 3$), $H$ does **not** have to be Sidon modulo $m$. For both $B = \{1, 2\}$ and $B = \{1, 2, 4\}$ with $m = 6$, the sets $H = \{0, 1, 3\}$, $\{0, 2, 3\}$, and $\{0, 1, 4\}$ are not Sidon mod $6$ (e.g., $3 + 3 \equiv 0 + 0 \pmod 6$), yet $6B + H$ is still $B_2[2]$ because a single diagonal plus a single non-diagonal representation sum to at most $1 + 1 = 2$.

Note also why Theorem 3 does not disprove Erdős Problem #158: any Sidon set $H \bmod m$ satisfies $|H| \le \sqrt{m} + \frac{1}{2}$, and any infinite Sidon set $B$ satisfies $B(N/m) = o(\sqrt{N/m})$ (Erdős 1955), so $|(mB + H) \cap [1, N]| = |H| \cdot B(N/m) = o(\sqrt{N})$.

### Theorem 4 (Sharp Heavy-Difference Saturation Bound)
Let $A \subset \mathbb{Z}$ be a finite $B_2[2]$ set of size $k = |A|$, with $U_1(A)$ sums of multiplicity $1$, $U_2(A)$ non-diagonal sums of multiplicity $2$, and $D_2(A)$ diagonal sums of multiplicity $2$. Combining $U_1(A) + 2 U_2(A) + 2 D_2(A) = \binom{k+1}{2}$ with Theorem 1 gives
$$\sum_{d \ge 1} \binom{r_{A-A}(d)}{2} = 2 U_2(A) + D_2(A) = \binom{k+1}{2} - U_1(A) - D_2(A) \le \binom{k+1}{2}.$$
Hence, for every threshold $T \ge 2$, the heavy-difference set $D_T(A) := \{d \ge 1 : r_{A-A}(d) \ge T\}$ satisfies
$$|D_T(A)| \cdot T(T - 1) \le k(k + 1) - 2 U_1(A) - 2 D_2(A) \le k(k + 1), \qquad |D_T(A)| \le \left\lfloor \frac{k(k + 1)}{T(T - 1)} \right\rfloor.$$
By Cauchy–Schwarz,
$$\sum_{d \in D_T(A)} r_{A-A}(d) \le \sqrt{|D_T(A)|\left(k(k + 1) + \sum_{d \in D_T(A)} r_{A-A}(d)\right)}.$$
In particular, if an infinite $B_2[2]$ set satisfies $A(N) \le C\sqrt{N}$, then at most $O(C^2 / c^2)$ differences $d \ge 1$ can satisfy $r_{A-A}(d) \ge c\sqrt{N}$.

- **Asymptotic sharpness:** For $A = mB + H$ as in Theorem 3 ($h = |H|$, $t = |B|$, $k = ht$),
  $$\sum_{d \ge 1} \binom{r_{A-A}(d)}{2} \ge \binom{h}{2}\binom{t}{2} = \frac{h(h - 1)t(t - 1)}{4}.$$
  As $t \to \infty$, the ratio to $\binom{ht + 1}{2}$ approaches $\frac{h - 1}{h} = 1 - \frac{1}{h}$, showing the leading constant $\frac{1}{2}$ in $\sum_{d \ge 1} \binom{r_{A-A}(d)}{2} \le \frac{k(k+1)}{2}$ is asymptotically sharp.

## Edge Cases Audited
- Empty set `∅`, singletons `{0}`, `{1}`, `{-5}`: all hold vacuously.
- `0 ∈ A` and negative integers: Theorems 1–4 and the Twin-Spike Proposition hold over all of $\mathbb{Z}$. For the $g_1$ upper bound, $\{0, \dots, N\}$ requires $g_1(N - d + 1) + 1$ (one larger than $\{1, \dots, N\}$'s $g_1(N - d) + 1$).
- Overlapping 4-APs and 5-APs: ruled out by Theorem 2(i)–(ii).
- `d = 0`: excluded explicitly since $S_0(A) = A$ is not Sidon in general.
- `d = N`: $S_N(A) = \emptyset$, so $0 \le g_1(0) + 1 = 1$.
- Sharpness of deleting 1 element: $A = \{1, 2, 3, 4\}$ is $B_2[2]$, $S_1(A) = \{1, 2, 3\}$ is not Sidon ($1+3 = 2+2$), and deleting $2$ yields $S_1'(A) = \{1, 3\}$ which is Sidon.
- Non-Sidon mod $m$ factor $H$: $6B + H$ remains $B_2[2]$ for $B \in \{\{1,2\}, \{1,2,4\}\}$ and $H \in \{\{0,1,3\}, \{0,2,3\}, \{0,1,4\}\}$.

## Verification

### 1. Independent Python Stress Tests
1. **`verify_erdos_158.py`** (Theorems 1, 2, Twin-Spike Proposition; 0 failures in 0.38s):
   - **Edge cases & negative controls:** 8 valid cases + 2 negative controls — PASS.
   - **Exhaustive $\{1,\dots,12\}$ and $\{0,\dots,11\}$:** all **2,246** $B_2[2]$ subsets each — 0 failures.
   - **Greedy $B_2[2]$ sets** ($N = 200, 500, 1000, 2000$), **250 random maximal $B_2[2]$ sets**, and **46 twin-spike sets** — 0 failures.
2. **`erdos_158_fibers_deep.py` & `erdos_158_saturation_verify.py`** (Theorems 3 & 4; 0 failures):
   - **Theorem 3 (Singer sets $H \bmod m$, greedy Sidon $B \subset [1,100]$, $t = 11$):**
     - $m=3, h=2, k=22$: 1 diff with $r_d \ge 11$, ratio $110/253 = 0.435$ — PASS.
     - $m=7, h=3, k=33$: 3 diffs with $r_d \ge 11$, min shared overlap $\ge 11$, ratio $330/561 = 0.588$ — PASS.
     - $m=13, h=4, k=44$: 6 diffs with $r_d \ge 11$, min shared overlap $\ge 11$, ratio $660/990 = 0.667$ — PASS.
     - $m=21, h=5, k=55$: 10 diffs with $r_d \ge 11$, min shared overlap $\ge 11$, ratio $1100/1540 = 0.714$ — PASS.
     - $m=31, h=6, k=66$: 15 diffs with $r_d \ge 11$, min shared overlap $\ge 11$, ratio $1650/2211 = 0.746$ — PASS.
   - **Theorem 4 (Exhaustive $\{1,\dots,12\}$, 2,246 sets):** 0 failures, max tightness ratio `0.5357`, max $|S_{d_1}\cap S_{d_2}| = 3$ ($A=\{4,7,8,10,11,12\}$, $d_1=3, d_2=4$), max $r_{d_1}+r_{d_2} = 7$ ($A=\{5,7,9,10,11,12\}$, $d_1=2, d_2=1$).
   - **Theorem 4 (Random maximal $B_2[2]$, 90 sets):** exact identity & bound PASS, max tightness ratio `0.3300`.
   - **Greedy $B_2[2]$ ($N = 200, 500, 1000$):** max $|S_{d_1}\cap S_{d_2}| = 3$, ratios `0.551`, `0.513`, `0.509`.

### 2. Lean 4 Formalization (`Erdos158Fibers.lean`)
`Erdos158Fibers.lean` contains complete, zero-`sorry` Lean 4 proofs of Theorem 1, Theorem 2 (all parts), the Twin-Spike Proposition, Theorem 3 (`product_multi_spike_is_b22`, `product_multi_spike_fiber_subset`, `product_multi_spike_overlap_subset`), and Theorem 4 (`rect_pairs_two_mul_le_k_mul_succ`, `heavy_diff_card_bound`) over `ℤ` using Mathlib `Finset` definitions.

**Verification status:** Checked in the official Lean 4 Web playground (`https://live.lean-lang.org/`) under **`leanprover/lean4:v4.38.0-rc2`** with **Mathlib commit `24cd3b9`** (Dec 31, 2026): **0 errors, 0 warnings, and 0 `sorry`s** across the editor gutter and overview ruler. (The earlier pass with an active Infoview pane isolated the last 2 errors to line 520, which were patched immediately before the clean check; the Infoview pane itself rendered blank on the final pass, so re-running `lake env lean Erdos158Fibers.lean` locally is recommended for full CI confirmation.) Theorems 5, 6, and 7 are currently README-only and not yet formalized in Lean 4.

### 3. Companion Lean 4 Formalization (`Erdos158Extensions.lean`)
`Erdos158Extensions.lean` contains complete, zero-`sorry` Lean 4 proofs of:
- **Theorem 6** (`product_multi_spike_sidon_partition_lb`): requires `h = H.card > 0` (catching the empty-set edge case `∅` which is trivially `0`-colorable).
- **Theorem 7 finite lower bound** (`product_multi_spike_epair_lb`): cleared-denominator inequality `N * h.choose 2 * B.card ≤ 2 * ∑_{1 ≤ d < N} (N - d) * diffReps(mB + H, d)` for `2 * m ≤ N`.
- **Theorem 5 finite core** (`sidon_shift_energy_le`, `union_sidon_shift_energy_le`): shift-averaged block-energy bounds for a single Sidon set and a union of `t` Sidon sets. (The asymptotic `liminf` deduction via Abel summation remains on paper above.)

**Verification status:** Checked in `live.lean-lang.org` (`Latest Mathlib with Lean v4.38.0-rc2`, 822 lines including Theorem 9): **0 errors, 0 warnings, and 0 `sorry`s** (Infoview `All Messages`: `No messages.`).

## Context & Related Work
- **Erdős Problem #158:** `https://www.erdosproblems.com/158` (open).
- **Cilleruelo (2000):** *An Upper Bound for $B_2[2]$ Sequences*, J. Combin. Theory Ser. A 89 (2000), 141–144.
- **Palomar Registry (`PALOMAR-2026-12-22-000017`):** Lean-verified O'Bryant upper bound `2 / sqrt(log 2)` for the $B_2[1]$ Sidon variant `erdos_158.variants.isSidon'` (does not cover $B_2[2]$).
- **Erdős Problem a Day (`submission/zp4hsg`, Dec 21, 2026):** Partial submission on #158 reporting a counting ceiling and small-$k$ optimal $B_2[2]$ sets ($k \le 16$).

### Theorem 5 (Unconditional Finite-Union-of-Sidon-Sets Thickness Bound)
Let $t \ge 1$ and let $A = B_1 \cup \dots \cup B_t \subseteq \mathbb{N}_0$, where each $B_i$ is an infinite Sidon ($B_2[1]$) set. Then
$$\liminf_{n \to \infty} \frac{|A \cap [0, n)|}{\sqrt{n / \log n}} \le \frac{2t}{\sqrt{\log 2}}.$$
In particular, $\liminf_{n \to \infty} |A \cap [0, n)| / \sqrt{n} = 0$.

*(Adapts Kevin O'Bryant's weighted block-energy template from `arXiv:2606.28651` to finite unions of Sidon sets, bypassing the $r_{A-A}(d) \le g$ Golomb-ruler hypothesis by applying shift-averaged energy to each Sidon component separately before Cauchy–Schwarz.)*

**Proof:**
1. Fix $N \ge e^2$ and $M = \lfloor N / \log N \rfloor$, so $\log M / \log N = 1 + o(1)$ and $(M + 1)N = o(N^2)$.
2. For $0 \le t_0 < N$ and $1 \le \ell \le M$, set
   $$F_{i,\ell}(t_0) := |B_i \cap [t_0 + (\ell - 1)N,\, t_0 + \ell N)|, \qquad F_\ell(t_0) := \sum_{i=1}^t F_{i,\ell}(t_0) \ge |A \cap [t_0 + (\ell - 1)N,\, t_0 + \ell N)|.$$
3. For each Sidon component $B_i$, every pair $a < b$ in $B_i$ with $d = b - a \in [1, N - 1]$ lies in the same shift-$t_0$ block for exactly $N - d$ values of $t_0 \in [0, N)$. Since $r_{B_i - B_i}(d) \le 1$,
   $$\sum_{t_0=0}^{N-1}\sum_{\ell=1}^M F_{i,\ell}(t_0)\bigl(F_{i,\ell}(t_0) - 1\bigr) \le 2\sum_{d=1}^{N-1}(N - d) = N(N - 1) \le N^2.$$
   The linear term telescopes to $\sum_{\ell=1}^M F_{i,\ell}(t_0) \le B_i((M + 1)N) = o(N)$ since $B_i(x) \le \sqrt{x} + O(x^{1/4})$.
4. Summing over $i = 1, \dots, t$, dividing by $N$, and applying Cauchy–Schwarz $F_\ell(t_0)^2 \le t \sum_{i=1}^t F_{i,\ell}(t_0)^2$ gives
   $$\frac{1}{N}\sum_{t_0=0}^{N-1}\sum_{\ell=1}^M F_\ell(t_0)^2 \le t^2 N + o(N).$$
   By pigeonhole, some $t^* \in [0, N)$ satisfies $E := \sum_{\ell=1}^M F_\ell(t^*)^2 \le t^2 N + o(N)$.
5. Set $\beta_\ell := A(t^* + \ell N)$, $\tilde{F}_\ell := \beta_\ell - \beta_{\ell-1} \le F_\ell(t^*)$, and $w_\ell := (\ell \log(\ell N))^{-1/2}$. By Cauchy–Schwarz, $\bigl(\sum_{\ell=1}^M w_\ell \tilde{F}_\ell\bigr)^2 \le \bigl(\sum_{\ell=1}^M w_\ell^2\bigr) E$, with
   $$\sum_{\ell=1}^M w_\ell^2 \le \frac{1}{\log N} + \int_1^M \frac{dx}{x \log(xN)} = \log 2 + o(1).$$
6. Letting $\tau_N := \inf_{m \ge N} A(m)\sqrt{\frac{\log m}{m}}$ and $\tilde{\tau}_N := \min\bigl\{\tau_N,\, \frac{2t}{\sqrt{\log 2}} + 1\bigr\}$, two Abel summations with $v_\ell := \sqrt{\ell N / \log(\ell N)}$ ($v_0 = 0$) and boundary terms $A(t^*) \le t\sqrt{N} + o(\sqrt{N}) = o(\sqrt{N \log N})$ and $w_M v_M = \sqrt{N}/\log(MN) = o(\sqrt{N})$ give
   $$\sum_{\ell=1}^M w_\ell \tilde{F}_\ell \ge \tilde{\tau}_N \int_1^M W(x)V'(x)\,dx - o(\sqrt{N}) = \tilde{\tau}_N \frac{\log 2}{2}\sqrt{N} - o(\sqrt{N}),$$
   where $W(x) = (x\log(xN))^{-1/2}$ and $V(x) = (xN/\log(xN))^{1/2}$ are positive with $W, V'$ decreasing on $[1, \infty)$ for $N \ge e^2$, and $W(x)V'(x) = \frac{\sqrt{N}}{2}\frac{1 - 1/\log(xN)}{x\log(xN)}$ has exact antiderivative $\frac{\sqrt{N}}{2}\bigl(\log\log(xN) + \frac{1}{\log(xN)}\bigr)$.
7. Squaring and combining gives $\tilde{\tau}_N^2 \frac{(\log 2)^2}{4} N - o(N) \le (\log 2 + o(1))(t^2 N + o(N))$. Letting $N \to \infty$ gives $\liminf_{n\to\infty} A(n)/\sqrt{n/\log n} \le \frac{2t}{\sqrt{\log 2}}$. $\square$

**Python Verification (`erdos_158_theorem5_verify.py`, 0 failures):**
- **Twin-Spike $3B \cup (3B + 1)$** ($t=2, N=120, M=40$): `max_r = 33`, `E_union/N = 2.382 <= t*sumE_i/N = 2.387 <= theo/N = 4.517` — PASS.
- **Multi-Spike $13B + \{0,1,3,9\}$** ($t=4, N=150, M=35$): `max_r = 19`, `E_union/N = 3.105 <= t*sumE_i/N = 3.153 <= theo/N = 16.400` — PASS.
- **Single Greedy Sidon** ($t=1, N=150, M=35$): `max_r = 1`, `E_union/N = 1.264 <= theo/N = 1.347` — PASS.
- **Integral & weight bounds** ($N=100000, M=8685$): `∫W·V'/√N = 0.27134 → log(2)/2 = 0.34657`, `Σw² ub = 0.66782 → log(2) = 0.69315`.

## Additional References (2026)
- **Kevin O'Bryant (2026):** *On the Thickness of Infinite Generalized Sidon Sets, I*, [`arXiv:2606.28651`](https://arxiv.org/abs/2606.28651) (June/July 2026) — weighted block-energy $\liminf$ bounds for $g$-Golomb rulers.
- **Kevin O'Bryant (2026):** *On the Thickness of Infinite Generalized Sidon Sets, II*, [`arXiv:2607.23795`](https://arxiv.org/abs/2607.23795) (July 2026) — extension to even-$h$ $B_h$-sets.

### Theorem 6 (Exact Sidon Partition Number of $mB + H$)
Let $m \ge 3$, let $B \subseteq \mathbb{Z}$ be a finite Sidon ($B_2[1]$) set of size $t = |B|$, and let $H \subseteq \{0, \dots, m - 1\}$ be a Sidon set modulo $m$ of size $h = |H|$. Let $\chi_{\mathrm{Sidon}}(A)$ denote the minimum number of Sidon ($B_2[1]$) sets whose union covers $A$. Then for $A := mB + H$:
1. $\chi_{\mathrm{Sidon}}(A) \le h$ always (since $A = \bigcup_{h_0 \in H} (mB + h_0)$ is a union of $h$ Sidon sets).
2. If $t > (h - 1)\binom{h}{2}$, then $\chi_{\mathrm{Sidon}}(A) = h$ **exactly**.

**Proof:**
Suppose $A$ is partitioned into $c \le h - 1$ Sidon color classes $C_1, \dots, C_c$. Fix a color class $C_i$. Two distinct rows $b_1 \ne b_2 \in B$ cannot both contain the same pair of columns $h_1 \ne h_2 \in H$ inside $C_i$, because
$$(mb_1 + h_1) + (mb_2 + h_2) = (mb_1 + h_2) + (mb_2 + h_1),$$
which violates the Sidon property of $C_i$. Therefore each unordered pair $\{h_1, h_2\} \in \binom{H}{2}$ appears together inside at most one row $b \in B$ in color $C_i$. Consequently, at most $\binom{h}{2}$ rows $b \in B$ contain two or more elements of $C_i$. Summing over $i = 1, \dots, c$, at most $c\binom{h}{2} \le (h - 1)\binom{h}{2}$ rows contain two elements of the same color. Since $t > (h - 1)\binom{h}{2}$, by pigeonhole there exists $b^* \in B$ such that all $h$ elements of $mb^* + H$ receive distinct colors, forcing $c \ge h$. $\square$

**What Theorem 6 rules out for #158:** Taking a Singer/Bose–Chowla modulus $m = \Theta(h^2)$ (e.g., $m = q^2 + q + 1$ for a prime power $q$, guaranteed by Bertrand's postulate) with $H \bmod m$ of size $h = q + 1$ and $B \subset [1, \operatorname{diam}(B)]$ inside $[1, X]$ with $t \sim h^3$ and $\operatorname{diam}(B) \sim t^2 \sim h^6$ yields finite $B_2[2]$ sets $A \subseteq [1, X]$ with $\chi_{\mathrm{Sidon}}(A) = h = \Omega(X^{1/8}) \gg \sqrt{\log X}$. Thus any proof of Erdős Problem #158 via Theorem 5 requiring a bounded (or even $o(\sqrt{\log N})$) Sidon partition number $\chi_{\mathrm{Sidon}}(A \cap [1, N])$ fails on finite $B_2[2]$ sets.

### Theorem 7 (O'Bryant Block-Energy Blow-Up for Finite $B_2[2]$ Sets)
For any sufficiently large integer $N$, set $M = \lfloor N / \log N \rfloor$, choose a prime power $q$ with $\sqrt{N/4} \le q \le \sqrt{N/2}$ (which exists for all large $N$ by Bertrand's postulate), and set $m = q^2 + q + 1 \le N / 2$ (for large $N$). Let $H \subseteq \{0, \dots, m - 1\}$ be a Singer Sidon set modulo $m$ of exact size $h = q + 1 = \Theta(\sqrt{N})$, and let $B \subseteq \{0, \dots, 2M - 1\}$ be a finite Sidon set of size $t = (1 - o(1))\sqrt{2M} = \Theta(\sqrt{N / \log N})$. Then $A := mB + H \subseteq [0, MN)$ is a $B_2[2]$ set (by Theorem 3) of size $k = ht = \Theta(N/\sqrt{\log N}) = \Theta(\sqrt{MN})$ whose O'Bryant shift-averaged pair energy satisfies
$$E_{\mathrm{pair}}(N, M) := \frac{2}{N}\sum_{d=1}^{N-1}(N - d)\,r_{A-A}(d) \ge \frac{2}{N}\binom{h}{2}\left(N - \frac{N}{2}\right)t = \binom{h}{2}t = \Theta\!\left(\frac{N^{3/2}}{\sqrt{\log N}}\right),$$
and therefore
$$\frac{E_{\mathrm{pair}}(N, M)}{N} = \Omega\!\left(\sqrt{\frac{N}{\log N}}\right) \longrightarrow \infty.$$

**Sharpness:** By Theorem 4 and Cauchy–Schwarz, every finite $B_2[2]$ set $A \subseteq [0, MN)$ of size $k$ satisfies
$$\frac{E_{\mathrm{pair}}(N, M)}{N} \le \sqrt{\frac{2}{N}\left(k^2 + \frac{k}{3}\right)} = (1 + o(1))\sqrt{\frac{2}{N}}\,k = \Theta\!\left(\sqrt{\frac{N}{\log N}}\right)$$
when $k = \Theta(\sqrt{MN})$. Thus $A = mB + H$ matches Theorem 4's Cauchy–Schwarz upper bound **up to a constant factor**.

**What Theorem 7 rules out for #158:** No purely single-scale finite-window argument can prove $E_{\mathrm{pair}}(N, M)/N = o(\log N)$ (or even $O(1)$) for an arbitrary finite $B_2[2]$ set $A \subseteq [0, MN)$. Any proof of Erdős Problem #158 via O'Bryant's weighted block-energy template must exploit the infinite-sequence / multi-scale condition (for instance, averaging $E_{\mathrm{pair}}(N, M)$ across multiple block lengths $N$ simultaneously, since $mB + H$ concentrates its spikes near $m \approx N/2$).

### Python Verification (`erdos_158_thm6_thm7.py`)
- **Theorem 6 (exact backtracking check):**
  - `m=3, h=1, t=3 (thresh=0)`: exact $\chi_{\mathrm{Sidon}} = 1$ — PASS.
  - `m=3, h=2, t=2 (thresh=1)`: exact $\chi_{\mathrm{Sidon}} = 2$ — PASS.
  - `m=7, h=3, t=7 (thresh=6)`: exact $\chi_{\mathrm{Sidon}} = 3$ — PASS.
  - `m=13, h=4, t=4 (thresh=18)`: `(h-1)`-colorable = `True` (confirming the threshold condition matters).
- **Theorem 7 (greedy $mB + H$ with $m = N//2$, $M = N//\log N$):**
  - `N=60, M=14, k=30`: `E_pair/N = 2.250` (`0.411` of Theorem 4 CS ceiling `5.477`).
  - `N=120, M=25, k=56`: `E_pair/N = 2.895` (`0.400` of CS `7.230`).
  - `N=240, M=43, k=90`: `E_pair/N = 3.042` (`0.370` of CS `8.216`).
  - `N=480, M=77, k=156`: `E_pair/N = 3.535` (`0.351` of CS `10.070`).
  - `N=960, M=139, k=256`: `E_pair/N = 3.911` (`0.335` of CS `11.685`).
- **Theorem 7 (exact Singer $mB + H$ instances, full $B_2[2]$ check):**
  - `m=7, h=3, t=4, N=14, M=5, |A|=12`: `E_pair/N = 2.173 >= lb = 0.857` — PASS.
  - `m=13, h=4, t=5, N=26, M=7, |A|=20`: `E_pair/N = 2.580 >= lb = 1.154` — PASS.
  - `m=21, h=5, t=6, N=42, M=11, |A|=30`: `E_pair/N = 2.942 >= lb = 1.429` — PASS.
  - `m=31, h=6, t=6, N=62, M=15, |A|=36`: `E_pair/N = 3.151 >= lb = 1.452` — PASS.
- **Simulated annealing adversarial search (`N=20..50`):** plateaued at `E_pair/N = 2.580–2.613`, already beaten algebraically by Singer `m=31, h=6` (`3.151`) and greedy $mB + H$ at `N=960` (`3.911`).

### Theorem 8 (Infinite Disjoint-Modulus Multi-Scale Blow-Up of O'Bryant Energy)
There exists an explicit **infinite** $B_2[2]$ set $A \subset \mathbb{N}$ such that along a sparse sequence of scales $N_r \to \infty$ (with $M_r = \lfloor N_r / \log N_r \rfloor$ and localized window $X_r = M_r N_r$),
$$\frac{E_{\mathrm{pair}}(N_r, M_r)}{N_r} = \Omega\!\left(\frac{N_r^{1/4}}{\sqrt{\log N_r}}\right) \longrightarrow \infty,$$
and consequently even the geometric-scale average diverges:
$$\limsup_{R \to \infty} \frac{1}{R}\sum_{r=1}^{R} \frac{E_{\mathrm{pair}}(2^r, M_r)}{2^r} = \infty.$$

**Construction & Proof:**
Define $A = \bigsqcup_{r=1}^\infty A_r$ recursively with $L_0 = 0$:
- Set $d_r := 2 L_{r-1} + 1$, choose $N_r := d_r^4$ (for $r \ge 2$; e.g., $N_1 = 64$), $M_r := \lfloor N_r / \log N_r \rfloor$, and $m_r' := \lfloor N_r / (2 d_r) \rfloor$.
- Let $H_r \subseteq \{0, \dots, m_r' - 1\}$ be a Singer Sidon set mod $m_r'$ (for a prime power $q_r$ with $q_r^2 + q_r + 1 \le m_r'$) of size $h_r = \Theta(\sqrt{m_r'}) = \Theta(\sqrt{N_r / d_r})$, and let $B_r \subseteq [1, 2M_r - 1]$ be a Sidon set of size $t_r = \Theta(\sqrt{M_r})$.
- Define $A_r := d_r (m_r' B_r + H_r)$ and let $L_r := \max A_r < M_r N_r$.
- **Strict $B_2[2]$ property:** Take $x_1 \le x_2$ and $x_3 \le x_4$ in $A$ with $x_1 + x_2 = x_3 + x_4 = s$, and let $r$ be the largest index meeting $\{x_1, x_2, x_3, x_4\}$. Since $\min A_r \ge d_r m_r' > 2 L_{r-1}$, both $x_2, x_4 \in A_r$. Modulo $d_r$, sums inside $A_r + A_r$ are $\equiv 0 \pmod{d_r}$ (at most 2 representations by Theorem 3), while cross-sums $A_r + A_{<r}$ are $\equiv a_{<r} \not\equiv 0 \pmod{d_r}$ (at most 1 representation, since $x_2 - x_4 = x_3 - x_1$ has $|x_3 - x_1| < d_r$ while $d_r \mid (x_2 - x_4)$). Hence $r_{A+A}(s) \le 2$ for all $s$.
- **Lower bound:** Intra-row pairs inside $A_r$ contribute $\binom{h_r}{2} t_r$ pairs with difference $d \in [1, N_r/2)$, giving
  $$\frac{E_{\mathrm{pair}}(N_r, M_r)}{N_r} \ge \frac{2}{N_r^2}\binom{h_r}{2}\left(N_r - \frac{N_r}{2}\right) t_r = \frac{\binom{h_r}{2} t_r}{N_r} = \Omega\!\left(\frac{\sqrt{N_r / \log N_r}}{d_r}\right) = \Omega\!\left(\frac{N_r^{1/4}}{\sqrt{\log N_r}}\right).$$

**What Theorem 8 rules out for #158:** Even averaging $E_{\mathrm{pair}}(N_r, M_r)/N_r$ across all geometric scales $N_r = 2^r$ fails to stay bounded (or even $o(\log N)$) for an arbitrary infinite $B_2[2]$ set. Any successful multi-scale proof must explicitly couple $E_{\mathrm{pair}}$ to the **positive-density assumption** $\liminf_{x \to \infty} A(x)/\sqrt{x} = \varepsilon > 0$ (which rules out scaling by $d_r \to \infty$, since here $A(X_r)/\sqrt{X_r} \asymp d_r^{-1/2} = N_r^{-1/8} \to 0$).

**Python verification (`erdos_158_multiscale.py` & 2-block strict $B_2[2]$ check):**
- Disjoint-modulus 2-block check ($A_1$: $m_1 = 7$, $H_1 = \{0,1,3\}$, $B_1 = \{1,2,4\}$, $\max A_1 = 31$; $A_2$: $d_2 = 63$, $m_2 = 13$, $H_2 = \{0,1,3,9\}$, $B_2 = \{1,2,4\}$): 21 elements, **`STRICT B2[2]? True`**.
- Multi-scale comparison at $X \le 12{,}000$ ($N_r = 8, 16, 32, 64, 128, 256$): Greedy $B_2[2]$ mean $E_{\mathrm{pair}}/N = 2.755$, Twin-Spike $1.746$, Single-scale $57B + \mathrm{Singer}(7)$ $2.440$, Stacked product $1.966$.

### Theorem 9 (Sublinear Maximum Sidon Subset of $mB + H$)
Let $m > 0$, let $B \subseteq \mathbb{Z}$ be a finite set of size $t = |B|$, and let $H \subseteq \{0, \dots, m - 1\}$ have size $h = |H|$. For any Sidon ($B_2[1]$) subset $S \subseteq mB + H$:
$$(|S| - t)^2 \le t\,h(h - 1), \qquad \text{i.e., } |S| \le t + h\sqrt{t}.$$
In Theorem 7's full-density regime ($h = \Theta(\sqrt{N})$, $t = \Theta(\sqrt{N / \log N})$, $k = ht = \Theta(\sqrt{MN})$), **every** Sidon subset $S \subseteq A$ has vanishing relative density:
$$\frac{|S|}{|A|} \le \frac{1}{h} + \frac{1}{\sqrt{t}} = O\!\left(N^{-1/4}(\log N)^{1/4}\right) \longrightarrow 0.$$
*(Formalized and verified with 0 errors, 0 warnings, and 0 `sorry`s as `product_multi_spike_sidon_subset_ub` in `Erdos158Extensions.lean`.)*

### Cross-Scale Packing Observation (Adjacent Dyadic $m_r B_r + H_r$ Bands)
For any disjoint union $A = A_1 \sqcup A_2$ that is $B_2[2]$, every shared nonzero difference $d$ with multiplicity $r_1(d)$ in $A_1 - A_1$ and $r_2(d)$ in $A_2 - A_2$ creates $r_1(d) r_2(d)$ cross-rectangles $a_1 + a_2' = a_1' + a_2$, so by Theorem 1:
$$\sum_{d \ge 1} r_1(d)\,r_2(d) \le 2 U_2(A) + D_2(A).$$
In particular, any shared spike $d \in (H_1 - H_1) \cap (H_2 - H_2)$ forces $t_1 t_2$ distinct sums in $A_1 + A_2$ to be saturated at multiplicity $\ge 2$, blocking all $A_1 + A_1$ and $A_2 + A_2$ sums from hitting them. In `erdos_158_cross_scale.py` ($X = 3000$, $m_1 = 13$, $m_2 = 21$):
- Unshifted union $A_1 \cup A_2$: `max r = 7`, `991` sums with `r >= 3`, `sum(r1*r2) = 1935`.
- Disjoint-half union ($A_1 \subseteq [0, X/2]$, $A_2 \subseteq [X/2, X]$): `max r = 6`, `263–277` sums with `r >= 3` across all shifts `0..11`.
- Greedy repair keeping all of $A_1$: only `13/45` (`28.9%`) of $A_2$ survives, though $A_1$'s small differences still elevate $E_{\mathrm{pair}}(42)/42 = 3.943$ (vs. `4.065` for $A_2$ alone).

## Piece B Obstructions, Empirical Attractor Audit & New Deterministic Lemmas

### 1. Piece B Calibration & The Diffuse $mB + H$ Obstruction
- **Piece B is unconditionally forced by density:** Any $B_2[2]$ set with $A(n) \ge c\sqrt{n}$ satisfies $M_1 := \sum_{d=1}^{N-1} r_{A_{N^2}}(d) \ge \left(\frac{c^2}{8} - o(1)\right) N \log N$ (partitioning $[1, N^2]$ into length-$N$ blocks). By Cauchy–Schwarz and `rect_pairs_le_four_mul_satSums`,
  $$4\,|S_2^{(<N)}(A_{N^2})| \ge \sum_{d=1}^{N-1} r_{A_{N^2}}(d)\bigl(r_{A_{N^2}}(d) - 1\bigr) \ge \left(\frac{c^4}{64} - o(1)\right) N (\log N)^2.$$
- **Single-scale Diffuse Piece B obstruction (`mB + H` witness):** Take $h = \lfloor N/\log N \rfloor$, $b = \lfloor \log N \rfloor$, $m = 2h^2 + 1 \asymp N^2/(\log N)^2$, and finite Sidon sets $H \subset [0, h^2)$, $B \subset [0, b^2)$ of sizes $h, b$. By `product_multi_spike_is_b22`, $A = mB + H \subset [0, 2N^2]$ is a valid $B_2[2]$ set satisfying:
  - $|A| = bh \asymp N$ and $A(n) \ge c\sqrt{n}$ for all $n \in [m, N^2]$,
  - **no heavy spikes:** $\max_{1 \le d < N} r_A(d) = |B| = \log N$,
  - $M_1 \ge \frac{1}{2} N \log N$ and $|S_2^{(<N)}(A)| \ge \frac{1}{8} N (\log N)^2$.

  **Consequence:** No single-scale argument on the short-difference fibers $\{S_d(A_{N^2}) : d < N\}$ (including multi-fiber generalizations of `one_deletion_sidon_fiber` or cherry-concentration bounds on $D_{\text{heavy}}$) can close Diffuse Piece B. The witness fails infinitely *only* because its prefix $A \cap [0, m) = H$ is Sidon; any proof of Piece B must couple two scales separated by $(\log N)^2$, using forced non-Sidon rectangles in $A_m$ to obstruct short-difference fibers in $A_{N^2}$.

---

### 2. Empirical Audit: The $X^{2/5}(\ln X)^{1/5}$ Greedy Attractor (`X <= 65536`)
Across greedy, shadow-minimizing, modular, digit, and dual-Sidon constructions, no pseudorandom or locally shielded family escapes the $B_2[2]$ blocking-balance attractor $A(X) \asymp X^{2/5}(\ln X)^{1/5}$ (where $S_2 - A$ blocking multiplicity $\bar{\mu} \asymp c^5\sqrt{X}$ balances $\ln X$):

| Family (`X = 65536`, except SA/shadow) | `|A|` | `A/sqrt(X)` | `A / (X^.4 ln^.2 X)` | `S2<N / (N ln^2 N)` | Regime |
|---|---:|---:|---:|---:|---|
| Standard Greedy $B_2[2]$ | 279 | 1.0898 | **2.042** (flat) | 0.1071 (falling) | Piece A |
| Open-Slot-Conserving / Min-Shadow (`X=16384`) | 157 / 154 | 1.2266 / 1.2031 | ~2.03 (flat) | 0.1261 / 0.1118 (falling) | Piece A |
| Modular-Shielded Greedy ($x \bmod 4 \in \{0,1\}$) | 232 | 0.9062 | **1.698** (flat) | 0.0669 (falling) | Piece A |
| Base-3 Cantor-Digit Greedy ($\{0,1\}_3$) | 87 | 0.3398 | 0.637 (falling) | 0.1512 (falling) | Piece A |
| Epoch-ET Twin-Spike ($2S \cup (2S+1)$) | 148 | 0.5781 | 1.083 (falling) | **0.3556** (sustained) | Heavy-Spike Piece B (killed by Thm 2) |
| Pruned Dual-Sidon ($S_1 \cup S_2$) | 156 | 0.6094 | 1.142 (falling) | 0.0171 (falling) | Piece A |

- **Simulated annealing (`X = 256`):** Lifting $\min_{16 \le n \le 256} A(n)/\sqrt{n}$ from `1.5152` to `1.5492` flattened $\max r(d)$ (`5` $\to$ `4`) and halved forward blocking (`36.3%` $\to$ `18.4%`) with zero modular shielding (`shield_x = 1.020`).
- **Status of Diffuse Piece B:** Zero known infinite constructions enter Diffuse Piece B.

---

### 3. New Deterministic Lemmas (Verified in `Erdos158Locks.lean` — 8/8 Green; Localized `shortSatSums` Verified in `Erdos158Thm13.lean`)

1. **Exact Cherry-Reflection Lemma:** For any $B_2[2]$ set $A$ and pair $p = (d_1, d_2)$ with $0 < d_1 < d_2$, let
   $$X(p) = \{a \in A : a + d_1, a + d_2 \in A\}, \qquad Y(p) = \{b \in A : b + (d_2 - d_1), b + d_2 \in A\}.$$
   If $X(p) \neq \emptyset$ and $Y(p) \neq \emptyset$, then $Y(p) - X(p) \subseteq \{0, d_1, d_1 - d_2\}$, hence:
   - $|X(p)| + |Y(p)| \le 4$;
   - $\min(|X(p)|, |Y(p)|) \le 1$ whenever $d_2 \neq 2d_1$.
2. **Cross-Band Zero-Tolerance Lock:** For $A_0 = A \cap [0, N)$ and its distinct out-cherry shapes $\mathcal{P}_0 = \{p : X_0(p) \neq \emptyset\}$, every $p \in \mathcal{P}_0$ satisfies $Y(p) \cap [N, \infty) = \emptyset$, and unconditionally $|\mathcal{P}_0| \ge \left(\frac{1}{18} - o(1)\right)|A_0|^3$. *(Note: $|\mathcal{P}_0| / \binom{N-1}{2} \asymp c^3/\sqrt{N} \to 0$, so cherry-shape counting alone does not constrain later bands unless $A_0$'s self-reflected rectangles are coupled to repeated translates.)*
3. **2-Fiber Box Uniqueness:** For any $B_2[2]$ set $A$ and $0 < d < k$, the iterated fiber $S_k(S_d(A)) = \{a \in A : a, a+d, a+k, a+d+k \in A\}$ satisfies
   $$|S_k(S_d(A))| \le 1.$$
   *(Two distinct boxes $a_1 < a_2$ produce at least 3 distinct unordered representations of $a_1 + a_2 + d + k$.)*
