#!/usr/bin/env python3
"""
Independent adversarial stress-test for Erdős Problem #158 structural theorems:
  - Theorem 1: Exact Rectangle-Difference Identity: sum_{d>=1} C(r_d, 2) = 2*U2(A) + D2(A)
  - Theorem 2:
      (i)   No non-adjacent 3-APs of step d >= 1
      (ii)  At most one 4-AP of step d >= 1 (hence no 5-AP)
      (iii) 1-Deletion Sidon Fiber Theorem: S_d(A) is Sidon if no 4-AP;
            else S_d(A) \ {a + d} is strictly Sidon of size |S_d(A)| - 1,
            giving r_{A-A}(d) <= g_1(N - d) + 1 for A ⊆ [1, N] (and g_1(N - d + 1) + 1 for A ⊆ [0, N])
  - Proposition (Twin-Spike Obstruction): For any Sidon set B, A = 3B ∪ (3B + 1) is B_2[2]
    with S_1(A) = 3B, hence r_{A-A}(1) = |B|.

Includes:
  1. Exhaustive enumeration of ALL B_2[2] subsets of {1, ..., 12} and {0, ..., 11}.
  2. Targeted edge cases: ∅, {0}, {1}, {0,1,2,3}, {1,2,3,4}, negative integers, 5-AP negative control.
  3. Greedy B_2[2] sets up to N = 2000.
  4. Random maximal B_2[2] sets (250 trials, N in {50, 100, 200, 400}).
  5. Twin-spike sets 3B ∪ (3B + 1) from greedy, random, and 0-containing Sidon sets B.
"""

from collections import Counter
import random
import time


def sum_counts(A):
    """Return Counter of unordered pair sums a + b with a <= b."""
    sc = Counter()
    L = list(A)
    n = len(L)
    for i in range(n):
        ai = L[i]
        for j in range(i, n):
            sc[ai + L[j]] += 1
    return sc


def is_b2_2(A):
    sc = sum_counts(A)
    return all(c <= 2 for c in sc.values()), sc


def is_sidon(S):
    sc = sum_counts(S)
    return all(c <= 1 for c in sc.values())


def verify_all_theorems(A, check_bound_domain=None):
    """Verify Theorem 1 and Theorem 2 (parts i, ii, iii) on a finite B_2[2] set A."""
    A_sorted = sorted(set(A))
    A_set = set(A_sorted)
    ok, sc = is_b2_2(A_sorted)
    assert ok, f"Input is not B_2[2]: {A_sorted}"

    # Difference multiplicities r_d for d >= 1
    diff_cnt = Counter()
    k = len(A_sorted)
    for i in range(k):
        ai = A_sorted[i]
        for j in range(i + 1, k):
            diff_cnt[A_sorted[j] - ai] += 1

    # Theorem 1: Exact Rectangle-Difference Identity
    lhs = sum(r * (r - 1) // 2 for r in diff_cnt.values())
    diag = {2 * a for a in A_set}
    U2 = sum(1 for s, c in sc.items() if c == 2 and s not in diag)
    D2 = sum(1 for s, c in sc.items() if c == 2 and s in diag)
    assert lhs == 2 * U2 + D2, f"Theorem 1 failed on {A_sorted}: lhs={lhs}, 2U2+D2={2*U2+D2}"

    # Theorem 2: Check every d >= 1 present in A - A
    ap4_count_seen = 0
    for d in diff_cnt:
        assert d >= 1
        Sd = [a for a in A_sorted if (a + d) in A_set]
        assert len(Sd) == diff_cnt[d]

        # 3-AP starts and 4-AP starts
        ap3_starts = [a for a in Sd if (a + 2 * d) in A_set]
        ap4_starts = [a for a in ap3_starts if (a + 3 * d) in A_set]
        ap5_starts = [a for a in ap4_starts if (a + 4 * d) in A_set]

        # Part (i): No non-adjacent 3-APs of step d
        assert len(ap3_starts) <= 2, f"3+ 3-APs for d={d} in {A_sorted}: {ap3_starts}"
        if len(ap3_starts) == 2:
            assert ap3_starts[1] - ap3_starts[0] == d, (
                f"Non-adjacent 3-APs for d={d} in {A_sorted}: {ap3_starts}"
            )

        # Part (ii): At most one 4-AP of step d, and no 5-AP
        assert len(ap4_starts) <= 1, f"Multiple 4-APs for d={d} in {A_sorted}: {ap4_starts}"
        assert len(ap5_starts) == 0, f"5-AP found for d={d} in {A_sorted}: {ap5_starts}"

        # Part (iii): 1-Deletion Sidon Fiber Theorem
        if len(ap4_starts) == 0:
            # No 4-AP => S_d(A) itself MUST be strictly Sidon
            assert is_sidon(Sd), f"S_d not Sidon despite no 4-AP for d={d} in {A_sorted}: {Sd}"
        else:
            ap4_count_seen += 1
            a0 = ap4_starts[0]
            assert not is_sidon(Sd), f"Expected S_d not Sidon when 4-AP exists: {Sd}"
            Sd_prime = [x for x in Sd if x != a0 + d]
            assert len(Sd_prime) == len(Sd) - 1
            assert is_sidon(Sd_prime), f"S_d' not Sidon for d={d} in {A_sorted}: {Sd_prime}"

        # Domain-specific check for bound with g_1
        if check_bound_domain == "pos":
            N = max(A_sorted) if A_sorted else 0
            assert all(1 <= x <= N - d for x in Sd)
        elif check_bound_domain == "zero":
            N = max(A_sorted) if A_sorted else 0
            assert all(0 <= x <= N - d for x in Sd)

    return U2, D2, ap4_count_seen


def enumerate_all_b2_2(universe):
    """Exact backtracking enumeration of ALL B_2[2] subsets of universe."""
    U = sorted(universe)
    n = len(U)
    count = 0
    with_4ap = 0
    with_3ap_only = 0
    sc = Counter()
    A = []

    def dfs(idx):
        nonlocal count, with_4ap, with_3ap_only
        if idx == n:
            count += 1
            _, _, ap4 = verify_all_theorems(A)
            if ap4 > 0:
                with_4ap += 1
            else:
                A_set = set(A)
                found_3 = any(
                    (b - a) >= 1 and (b + (b - a)) in A_set
                    for i, a in enumerate(A) for b in A[i + 1:]
                )
                if found_3:
                    with_3ap_only += 1
            return

        # Branch 1: skip U[idx]
        dfs(idx + 1)

        # Branch 2: include U[idx] if B_2[2] preserved
        x = U[idx]
        if sc[2 * x] >= 2:
            return
        if any(sc[a + x] >= 2 for a in A):
            return
        for a in A:
            sc[a + x] += 1
        sc[2 * x] += 1
        A.append(x)
        dfs(idx + 1)
        A.pop()
        sc[2 * x] -= 1
        if sc[2 * x] == 0:
            del sc[2 * x]
        for a in A:
            sc[a + x] -= 1
            if sc[a + x] == 0:
                del sc[a + x]

    dfs(0)
    return count, with_4ap, with_3ap_only


def greedy_b2_2(N):
    A = []
    sc = Counter()
    for x in range(1, N + 1):
        if sc[2 * x] >= 2 or any(sc[a + x] >= 2 for a in A):
            continue
        for a in A:
            sc[a + x] += 1
        sc[2 * x] += 1
        A.append(x)
    return A


def random_b2_2(N, rng, start=1):
    order = list(range(start, N + 1))
    rng.shuffle(order)
    A = []
    sc = Counter()
    for x in order:
        if sc[2 * x] >= 2 or any(sc[a + x] >= 2 for a in A):
            continue
        for a in A:
            sc[a + x] += 1
        sc[2 * x] += 1
        A.append(x)
    A.sort()
    return A


def greedy_sidon(M, start=1):
    B = []
    sums = set()
    for x in range(start, M + 1):
        if (2 * x) in sums or any((b + x) in sums for b in B):
            continue
        for b in B:
            sums.add(b + x)
        sums.add(2 * x)
        B.append(x)
    return B


def random_sidon(M, rng, start=0):
    order = list(range(start, M + 1))
    rng.shuffle(order)
    B = []
    sums = set()
    for x in order:
        if (2 * x) in sums or any((b + x) in sums for b in B):
            continue
        for b in B:
            sums.add(b + x)
        sums.add(2 * x)
        B.append(x)
    B.sort()
    return B


def main():
    t0 = time.time()
    rng = random.Random(20261231)

    # 1. Targeted edge cases (including 0, singletons, empty, negatives)
    edge_cases = [
        [],
        [0],
        [1],
        [-5],
        [-3, -2, -1, 0],
        [0, 1, 2, 3],
        [1, 2, 3, 4],
        [0, 1, 2, 3, 5],
        [-10, -7, -4, -1, 2],  # Wait: check if B_2[2] first (5-AP should FAIL is_b2_2!)
    ]
    for A in edge_cases[:-1]:
        verify_all_theorems(A)
    ok_5ap, _ = is_b2_2(edge_cases[-1])
    assert not ok_5ap, "Negative control (5-AP) unexpectedly passed B_2[2]!"
    # 4-AP + extra element giving 2 disjoint 3-APs (non-adjacent) should NOT be B_2[2]
    ok_nonadj, _ = is_b2_2([1, 2, 3, 10, 11, 12])
    assert not ok_nonadj, "Negative control (two non-adjacent 3-APs) unexpectedly passed B_2[2]!"
    print("[1. Edge cases & negative controls] 8 valid + 2 negative controls -> PASS")

    # 2. Exact exhaustive enumeration of ALL B_2[2] subsets of {1..12}
    c1, w4_1, w3_1 = enumerate_all_b2_2(range(1, 13))
    print(f"[2a. Exhaustive {{1..12}}] {c1} B_2[2] subsets ({w4_1} with a 4-AP, {w3_1} with 3-AP only) -> 0 failures")

    # 3. Exact exhaustive enumeration of ALL B_2[2] subsets of {0..11}
    c0, w4_0, w3_0 = enumerate_all_b2_2(range(0, 12))
    print(f"[2b. Exhaustive {{0..11}}] {c0} B_2[2] subsets ({w4_0} with a 4-AP, {w3_0} with 3-AP only) -> 0 failures")

    # 4. Greedy B_2[2] sets
    for N in (200, 500, 1000, 2000):
        A = greedy_b2_2(N)
        U2, D2, ap4 = verify_all_theorems(A, check_bound_domain="pos")
        print(f"[3. Greedy N={N:4d}] |A|={len(A):2d}, U2={U2:3d}, D2={D2:2d}, fibers_with_4AP={ap4} -> PASS")

    # 5. Random maximal B_2[2] sets (positive and zero-inclusive)
    total_rand = 0
    for N in (50, 100, 200, 400):
        for _ in range(50):
            A = random_b2_2(N, rng, start=1)
            verify_all_theorems(A, check_bound_domain="pos")
            total_rand += 1
    for _ in range(50):
        A = random_b2_2(120, rng, start=0)
        verify_all_theorems(A, check_bound_domain="zero")
        total_rand += 1
    print(f"[4. Random maximal B_2[2]] {total_rand} sets (incl. 50 with 0∈[0,120]) -> 0 failures")

    # 6. Twin-Spike Obstruction Proposition: A = 3B ∪ (3B + 1)
    twin_trials = 0
    for B in [
        [],
        [0],
        [0, 1, 3, 7],
        [-2, 0, 1, 5],
        greedy_sidon(200, start=0),
        greedy_sidon(500, start=1),
    ] + [random_sidon(250, rng, start=0) for _ in range(40)]:
        assert is_sidon(B)
        A = sorted({3 * b for b in B} | {3 * b + 1 for b in B})
        ok, _ = is_b2_2(A)
        assert ok, f"Twin-spike failed B_2[2] for B={B}"
        A_set = set(A)
        S1 = sorted(a for a in A if (a + 1) in A_set)
        assert S1 == sorted(3 * b for b in B), f"Expected S_1 = 3B, got {S1}"
        verify_all_theorems(A)
        twin_trials += 1
    print(f"[5. Twin-Spike A=3B∪(3B+1)] {twin_trials} sets (incl. ∅, 0∈B, negatives, greedy & random Sidon) -> 0 failures")

    print(f"ALL CHECKS PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
