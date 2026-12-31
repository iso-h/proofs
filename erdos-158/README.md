# Structural Fiber Theorems for Finite $B_2[2]$ Sets (Erdős Problem #158)

Self-contained proofs, an independent adversarial Python stress test, and a Lean 4 draft formalization of three elementary structural results for finite $B_2[2]$ sets, with an explicit novelty and scope statement regarding **Erdős Problem #158**.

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

## Edge Cases Audited
- Empty set `∅`, singletons `{0}`, `{1}`, `{-5}`: all hold vacuously.
- `0 ∈ A` and negative integers: Theorems 1, 2, and the Twin-Spike Proposition hold over all of $\mathbb{Z}$. For the $g_1$ upper bound, $\{0, \dots, N\}$ requires $g_1(N - d + 1) + 1$ (one larger than $\{1, \dots, N\}$'s $g_1(N - d) + 1$).
- Overlapping 4-APs and 5-APs: ruled out by Theorem 2(i)–(ii).
- `d = 0`: excluded explicitly since $S_0(A) = A$ is not Sidon in general.
- `d = N`: $S_N(A) = \emptyset$, so $0 \le g_1(0) + 1 = 1$.
- Sharpness of deleting 1 element: $A = \{1, 2, 3, 4\}$ is $B_2[2]$, $S_1(A) = \{1, 2, 3\}$ is not Sidon ($1+3 = 2+2$), and deleting $2$ yields $S_1'(A) = \{1, 3\}$ which is Sidon.

## Verification

### 1. Independent Python Stress Test (`verify_erdos_158.py`)
Run:
```bash
python3 verify_erdos_158.py
```
Verified output (0 failures in 0.38s):
- **Edge cases & negative controls:** 8 valid cases (`∅`, `{0}`, `{1}`, `{-5}`, `{-3,-2,-1,0}`, `{0,1,2,3}`, `{1,2,3,4}`, `{0,1,2,3,5}`) + 2 negative controls (5-AP `{-10,-7,-4,-1,2}`, non-adjacent 3-APs `{1,2,3,10,11,12}`) — PASS.
- **Exhaustive $\{1,\dots,12\}$:** all **2,246** $B_2[2]$ subsets (394 containing a 4-AP; 1,156 with a 3-AP only) — 0 failures.
- **Exhaustive $\{0,\dots,11\}$:** all **2,246** $B_2[2]$ subsets (394 containing a 4-AP; 1,156 with a 3-AP only) — 0 failures.
- **Greedy $B_2[2]$ sets** ($N = 200, 500, 1000, 2000$) — PASS.
- **Random maximal $B_2[2]$ sets:** 250 sets (50 each at $N = 50, 100, 200, 400$ on $[1,N]$, plus 50 on $[0, 120]$) — 0 failures.
- **Twin-spike sets $3B \cup (3B + 1)$:** 46 sets (including `∅`, `{0}`, `{0,1,3,7}`, `{-2,0,1,5}`, greedy Sidon sets up to $M = 500$, and 40 random Sidon sets on $[0,250]$) — 0 failures.

### 2. Lean 4 Formalization (`Erdos158Fibers.lean`)
`Erdos158Fibers.lean` contains complete, zero-`sorry` Lean 4 proofs of Theorem 1, Theorem 2 (all parts), and the Twin-Spike Proposition over `ℤ` using Mathlib `Finset` definitions.

**Important:** Lean 4 / `lake` is **not** installed in the sandbox VM where this package was authored, so `Erdos158Fibers.lean` has been audited by hand for logic and Mathlib API usage but has **not yet been machine-compiled**. Verify locally inside a Mathlib project with:
```bash
lake env lean Erdos158Fibers.lean
```

## Context & Related Work
- **Erdős Problem #158:** `https://www.erdosproblems.com/158` (open).
- **Cilleruelo (2000):** *An Upper Bound for $B_2[2]$ Sequences*, J. Combin. Theory Ser. A 89 (2000), 141–144.
- **Palomar Registry (`PALOMAR-2026-12-22-000017`):** Lean-verified O'Bryant upper bound `2 / sqrt(log 2)` for the $B_2[1]$ Sidon variant `erdos_158.variants.isSidon'` (does not cover $B_2[2]$).
- **Erdős Problem a Day (`submission/zp4hsg`, Dec 21, 2026):** Partial submission on #158 reporting a counting ceiling and small-$k$ optimal $B_2[2]$ sets ($k \le 16$).
