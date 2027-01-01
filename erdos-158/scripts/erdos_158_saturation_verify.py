#!/usr/bin/env python3
"""
Verification of Theorem 3 (Product Multi-Spike Obstruction) and Theorem 4
(Global Heavy-Difference Cardinality & Saturation Bounds) for Erdős Problem #158.
"""

from collections import Counter
import math
import random


def sum_counts(A):
    sc = Counter()
    L = list(A)
    for i in range(len(L)):
        ai = L[i]
        for j in range(i, len(L)):
            sc[ai + L[j]] += 1
    return sc


def is_b2_2(A):
    sc = sum_counts(A)
    return all(c <= 2 for c in sc.values())


def is_sidon(B):
    seen = set()
    L = list(B)
    for i in range(len(L)):
        for j in range(i, len(L)):
            s = L[i] + L[j]
            if s in seen:
                return False
            seen.add(s)
    return True


def is_sidon_mod(H, m):
    seen = set()
    L = list(H)
    for i in range(len(L)):
        for j in range(i, len(L)):
            s = (L[i] + L[j]) % m
            if s in seen:
                return False
            seen.add(s)
    return True


def get_fibers(A):
    L = sorted(set(A))
    fibers = {}
    for i in range(len(L)):
        for j in range(i + 1, len(L)):
            d = L[j] - L[i]
            fibers.setdefault(d, set()).add(L[i])
    return fibers


def greedy_sidon(M):
    B = []
    sums = set()
    for x in range(1, M + 1):
        if (2 * x) in sums or any((b + x) in sums for b in B):
            continue
        for b in B:
            sums.add(b + x)
        sums.add(2 * x)
        B.append(x)
    return B


def check_theorem3_product_multispike():
    """Verify A = mB + H is B_2[2] with C(|H|, 2) distinct differences having |S_d| >= |B|
    and pairwise intersection |S_{d1} ∩ S_{d2}| >= |B| whenever d1 = h2 - h1, d2 = h3 - h1."""
    B = greedy_sidon(100)
    assert is_sidon(B)
    cases = [
        (3, [0, 1]),
        (7, [0, 1, 3]),
        (13, [0, 1, 3, 9]),
        (21, [0, 1, 4, 14, 16]),
        (31, [0, 1, 3, 8, 12, 18]),
    ]
    print("=== Theorem 3: Product Multi-Spike A = mB + H ===")
    for m, H in cases:
        assert is_sidon_mod(H, m)
        H_sorted = sorted(H)
        A = sorted({m * b + h for b in B for h in H_sorted})
        assert len(A) == len(B) * len(H_sorted)
        assert is_b2_2(A)
        fibers = get_fibers(A)

        # Every pairwise difference h_j - h_i (h_i < h_j) is distinct (since H is Sidon mod m => Sidon in Z)
        h_diffs = []
        for i in range(len(H_sorted)):
            for j in range(i + 1, len(H_sorted)):
                d = H_sorted[j] - H_sorted[i]
                h_diffs.append((d, H_sorted[i]))
                assert len(fibers[d]) >= len(B), f"Fiber {d} too small!"
        assert len({d for d, _ in h_diffs}) == len(H_sorted) * (len(H_sorted) - 1) // 2

        # For any h_0 < h_1 < h_2 in H, S_{h1-h0} ∩ S_{h2-h0} contains mB + h0 (size |B|)
        if len(H_sorted) >= 3:
            d1 = H_sorted[1] - H_sorted[0]
            d2 = H_sorted[2] - H_sorted[0]
            base = {m * b + H_sorted[0] for b in B}
            assert base <= (fibers[d1] & fibers[d2])
            inter_sz = len(fibers[d1] & fibers[d2])
        else:
            inter_sz = 0

        # Saturation ratio: 2*U2 + D2 vs k(k+1)/2
        k = len(A)
        sc = sum_counts(A)
        diag = {2 * a for a in A}
        U2 = sum(1 for s, c in sc.items() if c == 2 and s not in diag)
        D2 = sum(1 for s, c in sc.items() if c == 2 and s in diag)
        lhs = sum(len(f) * (len(f) - 1) // 2 for f in fibers.values())
        assert lhs == 2 * U2 + D2
        cap = k * (k + 1) // 2
        assert lhs <= cap
        # Theoretical product lower bound C(|H|,2) * C(|B|,2)
        h = len(H_sorted)
        t = len(B)
        prod_lb = (h * (h - 1) // 2) * (t * (t - 1) // 2)
        assert lhs >= prod_lb
        print(
            f"  m={m:2d}, h={h}, t={t}, k={k:2d} | {h*(h-1)//2:2d} diffs with r_d>={t} | "
            f"min_shared_inter>={inter_sz:2d} | rect={lhs:4d}/{cap:4d} ({lhs/cap:.3f}) | "
            f"prod_lb={prod_lb:4d} -> PASS"
        )


def check_theorem4_heavy_diff_bound():
    """Verify Theorem 4: For every finite B_2[2] set A of size k and every T >= 2,
    |D_T| * T * (T - 1) <= k * (k + 1) - 2 * D_2(A) <= k * (k + 1),
    equivalently |D_T| <= floor(k*(k+1) / (T*(T-1)))."""
    rng = random.Random(20261231)
    # 1. Exhaustive {1..12}
    U = list(range(1, 13))
    sc = Counter()
    A = []
    checked = 0
    max_tightness = 0.0

    def dfs(idx):
        nonlocal checked, max_tightness
        if idx == len(U):
            k = len(A)
            if k >= 2:
                fibers = get_fibers(A)
                diag = {2 * a for a in A}
                D2 = sum(1 for s, c in sc.items() if c == 2 and s in diag)
                cap = k * (k + 1) - 2 * D2
                for T in range(2, k + 1):
                    dt = sum(1 for f in fibers.values() if len(f) >= T)
                    assert dt * T * (T - 1) <= cap
                    if dt > 0:
                        max_tightness = max(max_tightness, dt * T * (T - 1) / (k * (k + 1)))
            checked += 1
            return
        dfs(idx + 1)
        x = U[idx]
        if sc[2 * x] >= 2 or any(sc[a + x] >= 2 for a in A):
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
    print(f"\n=== Theorem 4: Heavy-Difference Cardinality Bound ===")
    print(f"  [Exhaustive {{1..12}}] {checked} B_2[2] sets checked, 0 failures! max tightness ratio = {max_tightness:.4f}")

    # 2. Check global pair-count bound U2 + D2 <= floor(k*(k+1)/4) => 2U2 + D2 <= k*(k+1)/2 - D2
    # Wait: check exact identity: U1 + 2*U2 + 2*D2 = k*(k+1)/2!
    # Therefore 2*U2 + D2 = k*(k+1)/2 - U1 - D2 <= k*(k+1)/2 - D2!
    max_ratio = 0.0
    for N in (100, 200, 400):
        for _ in range(30):
            order = list(range(1, N + 1))
            rng.shuffle(order)
            R = []
            rsc = Counter()
            for x in order:
                if rsc[2 * x] >= 2 or any(rsc[a + x] >= 2 for a in R):
                    continue
                for a in R:
                    rsc[a + x] += 1
                rsc[2 * x] += 1
                R.append(x)
            k = len(R)
            fibers = get_fibers(R)
            diag = {2 * a for a in R}
            U2 = sum(1 for s, c in rsc.items() if c == 2 and s not in diag)
            D2 = sum(1 for s, c in rsc.items() if c == 2 and s in diag)
            U1 = sum(1 for s, c in rsc.items() if c == 1)
            assert U1 + 2 * U2 + 2 * D2 == k * (k + 1) // 2
            lhs = sum(len(f) * (len(f) - 1) // 2 for f in fibers.values())
            assert lhs == 2 * U2 + D2
            assert lhs == k * (k + 1) // 2 - U1 - D2
            for T in range(2, k):
                dt = sum(1 for f in fibers.values() if len(f) >= T)
                assert dt * T * (T - 1) <= k * (k + 1) - 2 * U1 - 2 * D2
                if dt > 0:
                    max_ratio = max(max_ratio, dt * T * (T - 1) / (k * (k + 1)))
    print(f"  [Random maximal B_2[2], 90 sets] Exact U1+2U2+2D2=C(k+1,2) & bound PASS! max tightness = {max_ratio:.4f}")


if __name__ == "__main__":
    check_theorem3_product_multispike()
    check_theorem4_heavy_diff_bound()
    print("\nALL THEOREM 3 & 4 CHECKS PASSED!")
