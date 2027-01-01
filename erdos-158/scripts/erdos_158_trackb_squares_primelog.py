#!/usr/bin/env python3
"""Track B benchmark: {k^2} variants (M3 law + greedy/filtered/multi-residue) & Cilleruelo prime-log B2[2]."""
import math
import random
import time
from collections import Counter

ALPHA_REC = math.sqrt(6.0) - 2.0  # 0.44948974...


def sieve_primes(limit):
    if limit < 2:
        return []
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def greedy_b22_from_candidates(cands):
    """Exact greedy B2[2] subset of an ordered candidate sequence (returns kept list and |S2|)."""
    A = []
    s1 = set()
    s2 = set()
    for x in cands:
        if (x + x) in s2:
            continue
        ok = True
        for a in A:
            if (a + x) in s2:
                ok = False
                break
        if not ok:
            continue
        # Insert x
        for a in A:
            sm = a + x
            if sm in s1:
                s2.add(sm)
            else:
                s1.add(sm)
        d = x + x
        if d in s1:
            s2.add(d)
        else:
            s1.add(d)
        A.append(x)
    return A, len(s2)


def verify_b22_sample(A, label):
    r = Counter()
    n = len(A)
    for i in range(n):
        ai = A[i]
        for j in range(i, n):
            r[ai + A[j]] += 1
    mx = max(r.values(), default=0)
    assert mx <= 2, f"B2[2] violated in {label}: max_r={mx}"


def part_1_m3_moment_audit():
    print("=== PART 1: EXACT 6-TUPLE MOMENT M3 = sum C(r(n), 3) ON {k^2} VARIANTS ===")
    print(f"{'K':>5} {'Variant':<16} {'|Cand|':>6} {'M3':>9} {'M3/(K^2 ln^3 K)':>16} {'AlterEst':>9} {'ratio_vs_Full':>14}")
    primes_all = set(sieve_primes(1600))
    for K in (200, 400, 800, 1200):
        ln3 = math.log(K) ** 3
        variants = [
            ("Full {k^2}", [k * k for k in range(1, K + 1)]),
            ("Primes {p^2}", [k * k for k in range(1, K + 1) if k in primes_all]),
            ("Mod5 {1,4}", [k * k for k in range(1, K + 1) if (k % 5) in (1, 4)]),
        ]
        full_alt = None
        for name, cands in variants:
            cnt = Counter()
            nc = len(cands)
            for i in range(nc):
                ci = cands[i]
                for j in range(i, nc):
                    cnt[ci + cands[j]] += 1
            m3 = sum(v * (v - 1) * (v - 2) // 6 for v in cnt.values() if v >= 3)
            alt = (nc ** 1.2) / (m3 ** 0.2) if m3 > 0 else float(nc)
            if name == "Full {k^2}":
                full_alt = alt
            ratio = alt / full_alt if full_alt else 1.0
            print(f"{K:5d} {name:<16} {nc:6d} {m3:9d} {m3 / (K * K * ln3):16.6f} {alt:9.1f} {ratio:14.3f}")
        print("-" * 82)


def part_2_squares_benchmarks():
    N_MAX = 6_250_000  # K = 2500
    K_MAX = int(math.isqrt(N_MAX))
    checkpoints = [24_414, 97_656, 390_625, 1_562_500, 6_250_000]  # 4x steps in N (2x in K)
    print(f"\n=== PART 2: B2[2] SUBSETS OF SQUARES UP TO N = {N_MAX:,} (K = {K_MAX}) ===")
    print(f"{'Model':<22} {'|A(97k)|':>8} {'|A(390k)|':>9} {'|A(1.56M)|':>10} {'|A(6.25M)|':>10} "
          f"{'a_loc1':>7} {'a_loc2':>7} {'/N^0.4495':>10} {'|S2|/A^2':>8}")

    primes_set = set(sieve_primes(K_MAX))
    r13 = {1, 2, 4, 9, 11, 12}  # squares mod 13 in {1,3,4}: never sum to 0 mod 13
    rng = random.Random(15899)

    full_sq = [k * k for k in range(1, K_MAX + 1)]
    rand_sq = full_sq[:]
    rng.shuffle(rand_sq)

    multi_res = sorted(set(
        [2 * k * k for k in range(1, int(math.isqrt(N_MAX // 2)) + 1)]
        + [4 * k * k + 1 for k in range(1, int(math.isqrt(N_MAX // 4)) + 1)]
    ))
    multi_res = [x for x in multi_res if x <= N_MAX]

    models = [
        ("Sq_Greedy", full_sq),
        ("Sq_RandOrder", rand_sq),
        ("Sq_Primes", [k * k for k in range(1, K_MAX + 1) if k in primes_set]),
        ("Sq_Mod5Sieve", [k * k for k in range(1, K_MAX + 1) if (k % 5) in (1, 4)]),
        ("Sq_Mod5x13Sieve", [k * k for k in range(1, K_MAX + 1) if (k % 5) in (1, 4) and (k % 13) in r13]),
        ("MultiRes_2k2_4k2+1", multi_res),
    ]

    for name, cands in models:
        A, s2_cnt = greedy_b22_from_candidates(cands)
        if name in ("Sq_Greedy", "Sq_Primes", "MultiRes_2k2_4k2+1"):
            verify_b22_sample(A, name)
        A_sorted = sorted(A)
        counts = [sum(1 for x in A_sorted if x <= cp) for cp in checkpoints]
        # Local exponents over [97k -> 1.56M] (16x) and [390k -> 6.25M] (16x)
        a_loc1 = math.log(counts[3] / counts[1]) / math.log(16.0) if counts[1] > 0 else 0.0
        a_loc2 = math.log(counts[4] / counts[2]) / math.log(16.0) if counts[2] > 0 else 0.0
        ref = N_MAX ** ALPHA_REC
        s2_frac = s2_cnt / (len(A) ** 2) if A else 0.0
        print(f"{name:<22} {counts[1]:8d} {counts[2]:9d} {counts[3]:10d} {counts[4]:10d} "
              f"{a_loc1:7.3f} {a_loc2:7.3f} {counts[4] / ref:10.3f} {s2_frac:8.4f}")

    # Reference thresholds at N_MAX
    print(f"  Reference at N={N_MAX:,}: N^0.400 = {N_MAX**0.4:.1f}, "
          f"N^(sqrt(6)-2) = {N_MAX**ALPHA_REC:.1f}, sqrt(N) = {math.sqrt(N_MAX):.1f}")


def primitive_root(q):
    phi = q - 1
    facs, tmp, d = [], phi, 2
    while d * d <= tmp:
        if tmp % d == 0:
            facs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        facs.append(tmp)
    for g in range(2, q):
        if all(pow(g, phi // f, q) != 1 for f in facs):
            return g
    raise ValueError(q)


def dlog_table(q):
    g = primitive_root(q)
    tbl = {}
    cur = 1
    for e in range(q - 1):
        tbl[cur] = e
        cur = (cur * g) % q
    return tbl


def part_3_cilleruelo_primelog():
    print("\n=== PART 3: CILLERUELO DISCRETE-LOG B2[2] & QUADRATIC-DIGIT HYBRID ===")
    print(f"{'Construction':<26} {'Span X':>10} {'RawP':>5} {'Kept':>5} {'Surv%':>6} "
          f"{'log|A|/logX':>12} {'/X^0.4495':>10}")

    # Carry-free mixed radix: q_j = [11, 13, 17, 19], b_j = 2*q_j - 1 -> X = 641,025
    qs = [11, 13, 17, 19]
    dlogs = [dlog_table(q) for q in qs]
    primes = [p for p in sieve_primes(5000) if p not in qs]

    def build_radix(bases, use_quad=False):
        span = 1
        for b in bases:
            span *= b
        # Epoch primes up to P_max = int(span^0.45)
        p_lim = int(span ** ALPHA_REC)
        raw_p = [p for p in primes if p <= p_lim]
        cands = []
        for p in raw_p:
            val, mult = 0, 1
            for q, dt, b in zip(qs, dlogs, bases):
                d = dt[p % q]
                if use_quad:
                    # Pair discrete log with quadratic digit (p^2 mod q) inside enlarged radix
                    d = d + (q - 1) * ((p * p) % q)
                val += d * mult
                mult *= b
            cands.append(val)
        cands = sorted(set(cands))
        A, _ = greedy_b22_from_candidates(cands)
        verify_b22_sample(A, f"Cill_{len(bases)}")
        eff_alpha = math.log(len(A)) / math.log(span) if len(A) > 1 else 0.0
        return span, len(raw_p), len(A), eff_alpha

    # 1. Standard carry-free Cilleruelo (b_j = 2*q_j - 1)
    cf_bases = [2 * q - 1 for q in qs]
    sp, rp, kp, ea = build_radix(cf_bases, use_quad=False)
    print(f"{'Cilleruelo CarryFree':<26} {sp:10d} {rp:5d} {kp:5d} {100*kp/rp:5.1f}% {ea:12.4f} {kp/(sp**ALPHA_REC):10.3f}")

    # 2. Tighter radix (b_j = q_j, allowing carries and greedy B2[2] pruning)
    tight_bases = list(qs)
    sp, rp, kp, ea = build_radix(tight_bases, use_quad=False)
    print(f"{'Cilleruelo TightRadix':<26} {sp:10d} {rp:5d} {kp:5d} {100*kp/rp:5.1f}% {ea:12.4f} {kp/(sp**ALPHA_REC):10.3f}")

    # 3. Hybrid Discrete-Log + Quadratic digit (only 2 primes q=11,13 since radix squares!)
    qs_h = [11, 13]
    dlogs_h = [dlog_table(q) for q in qs_h]
    quad_bases = [2 * (q * (q - 1)) for q in qs_h]
    span_h = quad_bases[0] * quad_bases[1]
    p_lim_h = int(span_h ** ALPHA_REC)
    raw_h = [p for p in primes if p <= p_lim_h and p not in qs_h]
    cands_h = sorted(set(
        (dlogs_h[0][p % 11] + 10 * ((p * p) % 11))
        + quad_bases[0] * (dlogs_h[1][p % 13] + 12 * ((p * p) % 13))
        for p in raw_h
    ))
    A_h, _ = greedy_b22_from_candidates(cands_h)
    verify_b22_sample(A_h, "HybridQuad")
    ea_h = math.log(len(A_h)) / math.log(span_h)
    print(f"{'Hybrid DLog+Quad (q=11,13)':<26} {span_h:10d} {len(raw_h):5d} {len(A_h):5d} "
          f"{100*len(A_h)/len(raw_h):5.1f}% {ea_h:12.4f} {len(A_h)/(span_h**ALPHA_REC):10.3f}")


if __name__ == "__main__":
    t0 = time.time()
    part_1_m3_moment_audit()
    part_2_squares_benchmarks()
    part_3_cilleruelo_primelog()
    print(f"\nBenchmark completed & B2[2]-verified in {time.time() - t0:.2f}s")
