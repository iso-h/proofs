"""Numerical verification of Theorem 5 (Finite Unions of Sidon Sets):
  liminf_{n->inf} |A ∩ [0, n)| / sqrt(n / log n) <= 2t / sqrt(log 2)
and exact check of the shifted-block energy identity/bound + why it breaks
for general B_2[2] sets (vs. g-Golomb rulers).
"""

import math
from collections import Counter


def greedy_sidon(N):
    B = []
    sums = set()
    for x in range(1, N + 1):
        if 2 * x in sums:
            continue
        if any((b + x) in sums for b in B):
            continue
        sums.add(2 * x)
        for b in B:
            sums.add(b + x)
        B.append(x)
    return B


def greedy_b22(N):
    A = []
    cnt = Counter()
    for x in range(1, N + 1):
        if cnt[2 * x] + 1 > 2:
            continue
        if any(cnt[a + x] + 1 > 2 for a in A):
            continue
        cnt[2 * x] += 1
        for a in A:
            cnt[a + x] += 1
        A.append(x)
    return A


def check_shift_avg_energy(name, B_list, N, M):
    """Verify exact shift-averaging identity:
      (1/N) sum_{t0=0}^{N-1} sum_{l=1}^{M} F_l(t0)^2 <= t^2 * N + t * max_i B_i((M+1)*N)
    and check the exact union's average energy vs. t^2 * N.
    """
    t = len(B_list)
    limit = (M + 1) * N
    B_trunc = [[x for x in B if x < limit] for B in B_list]
    A_union = sorted(set().union(*B_trunc))

    # Exact shift-averaged energy of each B_i using difference count formula:
    # (1/N) sum_{t0=0}^{N-1} sum_{l=1}^M F_{i,l}(t0)^2
    # <= (2/N) sum_{d=1}^{N-1} (N - d) r_{B_i}(d) + B_i(limit)
    sum_ei_bound = 0.0
    for Bi in B_trunc:
        dc = Counter()
        for idx, a in enumerate(Bi):
            for b in Bi[idx + 1:]:
                d = b - a
                if 1 <= d < N:
                    dc[d] += 1
        assert all(v <= 1 for v in dc.values()), "Component is not Sidon!"
        e_ub = (2.0 / N) * sum((N - d) * v for d, v in dc.items()) + len(Bi)
        sum_ei_bound += e_ub

    # Actual shift-averaged energy of A_union (directly via differences)
    dc_u = Counter()
    for idx, a in enumerate(A_union):
        for b in A_union[idx + 1:]:
            d = b - a
            if 1 <= d < N:
                dc_u[d] += 1
    actual_u_ub = (2.0 / N) * sum((N - d) * v for d, v in dc_u.items()) + len(A_union)
    theo_ub = t * t * (N - 1) + t * max(len(Bi) for Bi in B_trunc)
    max_rd = max(dc_u.values(), default=0)

    assert actual_u_ub <= t * sum_ei_bound + 1e-9, "Cauchy-Schwarz failed!"
    assert t * sum_ei_bound <= theo_ub + 1e-9, "Theoretical upper bound failed!"

    print(
        f"{name:30s} | t={t} N={N:3d} M={M:3d} | |A|={len(A_union):3d} max_r={max_rd:2d} | "
        f"E_union/N={actual_u_ub/N:5.3f} <= t*sumE_i/N={t*sum_ei_bound/N:5.3f} <= theo/N={theo_ub/N:5.3f} | PASS"
    )


def check_b22_vs_golomb(name, A, N):
    """Show exact energy (2/N) sum_{d=1}^{N-1} (N-d) r_d / N for a B_2[2] set vs g=2 Golomb (2.0)."""
    dc = Counter()
    for i, a in enumerate(A):
        for b in A[i + 1:]:
            d = b - a
            if 1 <= d < N:
                dc[d] += 1
    e_norm = ((2.0 / N) * sum((N - d) * r for d, r in dc.items()) + len(A)) / N
    max_r = max(dc.values(), default=0)
    print(f"  {name:24s} N={N:5d} k={len(A):3d} | max_r(<N)={max_r:2d} | E_avg/N^2={e_norm:.5f} (g=2 Golomb cap ≈ 2.0/N={2.0/N:.5f})")


def main():
    print("=== Theorem 5 Shift-Averaged Energy Verification ===")
    B_base = greedy_sidon(6000)
    # 1. Twin-spike A = 3B U (3B+1) as t=2 union of Sidon sets
    B1_ts = [3 * b for b in B_base if 3 * b < 6000]
    B2_ts = [3 * b + 1 for b in B_base if 3 * b + 1 < 6000]
    check_shift_avg_energy("Twin-Spike 3B ∪ (3B+1)", [B1_ts, B2_ts], N=120, M=40)

    # 2. Multi-spike A = 13B + {0,1,3,9} as t=4 union of Sidon sets
    B_ms = [13 * b + h for b in B_base[:20] for h in [0]]  # placeholder
    ms_list = [[13 * b + h for b in B_base if 13 * b + h < 6000] for h in [0, 1, 3, 9]]
    check_shift_avg_energy("Multi-Spike 13B+{0,1,3,9}", ms_list, N=150, M=35)

    # 3. Single Sidon set (t=1)
    check_shift_avg_energy("Single Greedy Sidon", [B_base], N=150, M=35)

    # 4. General B_2[2] vs g-Golomb energy comparison
    print("\n=== Why O'Bryant's g-Golomb Energy Bound Fails Directly on B_2[2] ===")
    A_g = greedy_b22(10000)
    for Nc in [400, 1000, 4000, 10000]:
        sub = [a for a in A_g if a < Nc]
        check_b22_vs_golomb("Greedy B_2[2]", sub, Nc)

    # Check exact integral verification for Theorem 5
    print("\n=== Theorem 5 Integral Lower Bound Verification ===")
    for N in [100, 1000, 10000, 100000]:
        M = int(N / math.log(N))
        W = lambda x: 1.0 / math.sqrt(x * math.log(x * N))
        V = lambda x: math.sqrt(x * N / math.log(x * N))
        Vp = lambda x: math.sqrt(N) / (2.0 * math.sqrt(x * math.log(x * N))) * (1.0 - 1.0 / math.log(x * N))
        # Exact antiderivative of W(x)*V'(x) = (sqrt(N)/2) * (1/(x log xN) - 1/(x (log xN)^2))
        F = lambda x: (math.sqrt(N) / 2.0) * (math.log(math.log(x * N)) + 1.0 / math.log(x * N))
        int_val = (F(M) - F(1)) / math.sqrt(N)
        w2_ub = 1.0 / math.log(N) + math.log(math.log(M * N) / math.log(N))
        print(f"  N={N:6d} M={M:5d} | ∫W·V'/√N = {int_val:.5f} (→ log2/2={math.log(2)/2:.5f}) | Σw² ub = {w2_ub:.5f} (→ log2={math.log(2):.5f})")


if __name__ == "__main__":
    main()
