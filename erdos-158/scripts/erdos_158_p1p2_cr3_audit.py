#!/usr/bin/env python3
"""Dyadic & epoch-boundary 6-tuple violation split on unpruned stitched P1uP2 lifts vs A_rand."""
import math
import random
import time
from collections import Counter


def make_p1p2(p):
    p1 = [2 * x + 4 * p * ((x * x) % p) for x in range(p)]
    p2 = [1 + 2 * x + 4 * p * ((2 * x * x) % p) for x in range(p)]
    return sorted(p1 + p2), 4 * p * p


def build_stitched_unpruned(primes, mode, rng):
    A = []
    offset = 0
    last_start = 0
    for p in primes:
        if mode == "RandShift":
            offset += rng.randint(1, 300)
        last_start = offset
        pts, width = make_p1p2(p)
        A.extend(offset + x for x in pts)
        offset += width
    return sorted(set(A)), offset, last_start


def sample_arand(X, c, rng):
    return [n for n in range(1, X) if rng.random() < min(1.0, c / (2.0 * math.sqrt(n)))]


def split_6tuples(A, cut):
    A0 = [a for a in A if a < cut]
    A1 = [a for a in A if a >= cut]
    c00, c01, c11 = Counter(), Counter(), Counter()
    n0, n1 = len(A0), len(A1)
    for i in range(n0):
        ai = A0[i]
        for j in range(i, n0):
            c00[ai + A0[j]] += 1
    for a in A0:
        for b in A1:
            c01[a + b] += 1
    for i in range(n1):
        ai = A1[i]
        for j in range(i, n1):
            c11[ai + A1[j]] += 1

    pure0 = s2xcr = s1xcr2 = cr3 = topmx = 0
    for s in set(c00) | set(c01) | set(c11):
        a, b, c = c00[s], c01[s], c11[s]
        if a + b + c < 3:
            continue
        p0 = math.comb(a, 3)
        s2c = math.comb(a, 2) * b
        s1c2 = a * math.comb(b, 2)
        c3 = math.comb(b, 3)
        pure0 += p0
        s2xcr += s2c
        s1xcr2 += s1c2
        cr3 += c3
        topmx += math.comb(a + b + c, 3) - (p0 + s2c + s1c2 + c3)
    return n0, n1, pure0, s2xcr, s1xcr2, cr3, topmx


def run_suite(label, primes, seed):
    rng = random.Random(seed)
    A_con, X_con, cut_con = build_stitched_unpruned(primes, "Contig", rng)
    A_rnd_s, X_rs, cut_rs = build_stitched_unpruned(primes, "RandShift", rng)
    c_match = len(A_con) / math.sqrt(X_con)
    A_ar = sample_arand(X_con, c_match, rng)

    print(f"\n=== {label} (primes={primes}, X={X_con:,}, |A|={len(A_con)}, c={c_match:.3f}) ===")
    print(f"{'Model':<16} {'Split':<7} {'|A0|':>4} {'|A1|':>4} {'Pure0':>6} {'S2xCr':>6} "
          f"{'S1xCr2':>6} {'Cr3':>6} {'TopMx':>6} {'(Cr3+S1C2)/XTot':>16}")
    print("-" * 92)

    cases = [
        ("P1uP2 Contig", A_con, X_con // 2, "Dyadic"),
        ("P1uP2 Contig", A_con, cut_con, "Epoch"),
        ("P1uP2 RandShift", A_rnd_s, X_rs // 2, "Dyadic"),
        ("P1uP2 RandShift", A_rnd_s, cut_rs, "Epoch"),
        ("A_rand(match)", A_ar, X_con // 2, "Dyadic"),
        ("A_rand(match)", A_ar, cut_con, "Epoch"),
    ]
    for name, A, cut, stype in cases:
        n0, n1, p0, s2c, s1c2, c3, tm = split_6tuples(A, cut)
        xtot = s2c + s1c2 + c3
        share = f"{100.0 * (c3 + s1c2) / xtot:5.1f}%" if xtot > 0 else "  n/a"
        print(f"{name:<16} {stype:<7} {n0:4d} {n1:4d} {p0:6d} {s2c:6d} "
              f"{s1c2:6d} {c3:6d} {tm:6d} {share:>16}")


if __name__ == "__main__":
    t0 = time.time()
    run_suite("5-EPOCH STITCH", [5, 11, 23, 47, 97], seed=15831)
    run_suite("6-EPOCH STITCH", [5, 11, 23, 47, 97, 197], seed=15832)
    print(f"\nCompleted in {time.time() - t0:.2f}s")
