#!/usr/bin/env python3
"""
Fast bitset-DP checker for Weak Schur-like number WS_k(2) at a target N.
Tests whether any 2-coloring of {1, ..., N} avoids all monochromatic disjoint
L, R with |L| = k + 1, |R| = k, and sum(L) = sum(R).
"""
import sys
import time

def make_dp_state(k, N):
    """Create initial DP table: dp[a][b] is a bitmask of (sum(L) - sum(R) + bias)."""
    # Max possible |sum(L) - sum(R)| is bounded by (k+1)*N
    bias = (k + 1) * N
    # dp[a][b] for 0 <= a <= k+1, 0 <= b <= k
    dp = [[0] * (k + 1) for _ in range(k + 2)]
    dp[0][0] = 1 << bias
    return dp, bias

def clone_and_add(dp, k, x, bias):
    """
    Insert element x into the current color class DP.
    Returns (new_dp, has_solution).
    """
    new_dp = [row[:] for row in dp]
    # Iterate backwards so x is used at most once (distinct / weak condition)
    for a in range(k + 1, -1, -1):
        for b in range(k, -1, -1):
            mask = dp[a][b]
            if not mask:
                continue
            if a + 1 <= k + 1:
                new_dp[a + 1][b] |= (mask << x)
            if b + 1 <= k:
                new_dp[a][b + 1] |= (mask >> x)

    has_sol = bool((new_dp[k + 1][k] >> bias) & 1)
    return new_dp, has_sol

def test_ws(k=6, N=28):
    print(f"Testing WS_{k}(2) on [1..{N}] (seeking valid 2-coloring avoiding order-{k} mono solutions)...")
    t0 = time.time()
    dp1_0, bias = make_dp_state(k, N)
    dp2_0, _ = make_dp_state(k, N)

    nodes = 0
    best_n = 0
    found_coloring = None
    colors = [0] * (N + 1)

    def dfs(i, dp1, dp2):
        nonlocal nodes, best_n, found_coloring
        nodes += 1
        if nodes % 200000 == 0:
            print(f"  ... {nodes} nodes, depth i={i}, best valid={best_n} ({time.time()-t0:.1f}s)", flush=True)

        if i > N:
            found_coloring = colors[1:N+1]
            return True

        if i - 1 > best_n:
            best_n = i - 1
            print(f"  [new depth] valid on [1..{best_n}]: {''.join(map(str, colors[1:i]))} ({time.time()-t0:.2f}s)", flush=True)

        # Symmetry breaking: force color of 1 to be 1
        opts = (1,) if i == 1 else (1, 2)
        for c in opts:
            if c == 1:
                ndp1, bad = clone_and_add(dp1, k, i, bias)
                if not bad:
                    colors[i] = 1
                    if dfs(i + 1, ndp1, dp2):
                        return True
            else:
                ndp2, bad = clone_and_add(dp2, k, i, bias)
                if not bad:
                    colors[i] = 2
                    if dfs(i + 1, dp1, ndp2):
                        return True
        colors[i] = 0
        return False

    ok = dfs(1, dp1_0, dp2_0)
    elapsed = time.time() - t0
    print(f"\nDone in {elapsed:.2f}s ({nodes} nodes).")
    if ok:
        print(f"VALID 2-COLORING EXISTS on [1..{N}] => WS_{k}(2) > {N}!")
        print(f"  coloring: {''.join(map(str, found_coloring))}")
    else:
        print(f"UNSAT on [1..{N}] => WS_{k}(2) <= {N} (combined with lower bound {4*k+4 if k%2==0 else 4*k+2}, exact!)")

if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    N = int(sys.argv[2]) if len(sys.argv) > 2 else (4 * k + 4 if k % 2 == 0 else 4 * k + 2)
    test_ws(k, N)
