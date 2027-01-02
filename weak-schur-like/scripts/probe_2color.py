#!/usr/bin/env python3
"""
Exact 2-color solver for Schur-like equation:
  x_1 + ... + x_{k+1} = y_1 + ... + y_k
(with distinct or non-distinct variables toggled by DISTINCT).
"""
import sys

def has_mono_sol(colors, n, k, distinct=False):
    """Check if the color just assigned to `n` completes a monochromatic solution."""
    c = colors[n]
    # Collect all elements of color c in 1..n
    elems = [x for x in range(1, n + 1) if colors[x] == c]
    if distinct and len(elems) < 2 * k + 1:
        return False

    # Fast check using reachable subset sums for small k
    # We only need to check solutions containing `n` (since 1..n-1 were valid).
    from itertools import combinations_with_replacement, combinations
    comb = combinations if distinct else combinations_with_replacement

    # Case 1: n is on the LHS (k+1 terms)
    for lhs_rest in comb([x for x in elems if x != n] if distinct else elems, k):
        s_lhs = n + sum(lhs_rest)
        used = set(lhs_rest) | {n}
        rhs_pool = [x for x in elems if x not in used] if distinct else elems
        for rhs in comb(rhs_pool, k):
            if sum(rhs) == s_lhs:
                return True

    # Case 2: n is on the RHS (k terms)
    for rhs_rest in comb([x for x in elems if x != n] if distinct else elems, k - 1):
        s_rhs = n + sum(rhs_rest)
        used = set(rhs_rest) | {n}
        lhs_pool = [x for x in elems if x not in used] if distinct else elems
        for lhs in comb(lhs_pool, k + 1):
            if sum(lhs) == s_rhs:
                return True

    return False

def find_max_valid(k, max_n=60, distinct=False):
    colors = [0] * (max_n + 1)
    best_n = 0
    best_col = None

    def bt(i):
        nonlocal best_n, best_col
        if i > max_n:
            best_n = max_n
            best_col = colors[1:max_n+1]
            return True
        if i - 1 > best_n:
            best_n = i - 1
            best_col = colors[1:i]
        # Symmetry breaking: force colors[1] = 1
        opts = (1,) if i == 1 else (1, 2)
        for c in opts:
            colors[i] = c
            if not has_mono_sol(colors, i, k, distinct):
                if bt(i + 1):
                    return True
        colors[i] = 0
        return False

    bt(1)
    return best_n + 1, best_col  # S_k(2) = max valid + 1

if __name__ == "__main__":
    distinct = ("--distinct" in sys.argv)
    print(f"Probing 2-color Schur-like S_k(2) (distinct={distinct}):")
    for k in range(1, 5):
        sk, col = find_max_valid(k, max_n=50, distinct=distinct)
        c_str = "".join(str(x) for x in col) if col else ""
        print(f"  k={k}: S_{k}(2) = {sk} | extremal 2-coloring on [1..{sk-1}]: {c_str}")
