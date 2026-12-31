# Structural Fiber Theorems for Finite $B_2[2]$ Sets (Erdős Problem #158)

Self-contained proofs, independent adversarial Python stress tests, and a Lean 4 draft formalization of four elementary structural results (plus one counterexample note) for finite $B_2[2]$ sets, with an explicit novelty and scope statement regarding **Erdős Problem #158**.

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
`Erdos158Fibers.lean` contains complete, zero-`sorry` Lean 4 proofs of Theorem 1, Theorem 2 (all parts), the Twin-Spike Proposition, Theorem 3 (`product_multi_spike_is_b22`, `product_multi_spike_fiber_subset`, `product_multi_spike_overlap_subset`), and Theorem 4 (`rect_pairs_le_choose_two`, `heavy_diff_card_bound`) over `ℤ` using Mathlib `Finset` definitions.

**Important:** Lean 4 / `lake` is **not** installed in the sandbox VM where this package was authored, so `Erdos158Fibers.lean` has been audited by hand for logic and Mathlib API usage but has **not yet been machine-compiled**. Verify locally inside a Mathlib project with:
```bash
lake env lean Erdos158Fibers.lean
```

## Context & Related Work
- **Erdős Problem #158:** `https://www.erdosproblems.com/158` (open).
- **Cilleruelo (2000):** *An Upper Bound for $B_2[2]$ Sequences*, J. Combin. Theory Ser. A 89 (2000), 141–144.
- **Palomar Registry (`PALOMAR-2026-12-22-000017`):** Lean-verified O'Bryant upper bound `2 / sqrt(log 2)` for the $B_2[1]$ Sidon variant `erdos_158.variants.isSidon'` (does not cover $B_2[2]$).
- **Erdős Problem a Day (`submission/zp4hsg`, Dec 21, 2026):** Partial submission on #158 reporting a counting ceiling and small-$k$ optimal $B_2[2]$ sets ($k \le 16$).
