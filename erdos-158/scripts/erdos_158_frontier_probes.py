#!/usr/bin/env python3
"""Four pure-Python frontier probes for Erdos Problem #158."""
import cmath
import math
import random
import time
from collections import Counter


def assert_b22(A, label=""):
    A = sorted(set(A))
    r = Counter()
    n = len(A)
    for i in range(n):
        ai = A[i]
        for j in range(i, n):
            r[ai + A[j]] += 1
    mx = max(r.values(), default=0)
    assert mx <= 2, f"B2[2] violated in {label}: max_r={mx}"
    return r


def max_fiber(A):
    A = sorted(set(A))
    diffs = Counter()
    n = len(A)
    for i in range(n):
        ai = A[i]
        for j in range(i + 1, n):
            diffs[A[j] - ai] += 1
    return max(diffs.values(), default=0)


class B22Builder:
    """Exact incremental B2[2] builder on [0, X)."""

    def __init__(self, X):
        self.X = X
        self.A = []
        self.in_A = bytearray(X)
        self.r = bytearray(2 * X)
        self.s2 = []
        self.blocked = bytearray(X)

    def can_add(self, x):
        return (not self.in_A[x]) and (not self.blocked[x]) and (self.r[2 * x] < 2)

    def new_s2_cost(self, x):
        r = self.r
        c = 1 if r[2 * x] == 1 else 0
        for a in self.A:
            if r[a + x] == 1:
                c += 1
        return c

    def add(self, x):
        X = self.X
        blocked = self.blocked
        for s in self.s2:
            y = s - x
            if 0 <= y < X:
                blocked[y] = 1
        self.in_A[x] = 1
        self.A.append(x)
        r = self.r
        A = self.A
        for a in A:
            s = a + x
            nv = r[s] + 1
            r[s] = nv
            if nv == 2:
                self.s2.append(s)
                for c in A:
                    y = s - c
                    if 0 <= y < X:
                        blocked[y] = 1


def bose_chowla_sidon(p):
    r = next(k for k in range(2, p) if pow(k, (p - 1) // 2, p) == p - 1)
    M = p * p - 1
    pfacs, tmp, d = [], M, 2
    while d * d <= tmp:
        if tmp % d == 0:
            pfacs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        pfacs.append(tmp)

    def mul(a, b):
        return ((a[0] * b[0] + r * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def fpow(a, e):
        res = (1, 0)
        while e:
            if e & 1:
                res = mul(res, a)
            a = mul(a, a)
            e >>= 1
        return res

    g = None
    for u in range(p):
        for v in range(1, p):
            if all(fpow((u, v), M // q) != (1, 0) for q in pfacs):
                g = (u, v)
                break
        if g:
            break
    S, cur = [], (1, 0)
    for k in range(M):
        if cur[1] == 1:
            S.append(k)
        cur = mul(cur, g)
    return sorted(S), M


def make_p1p2(p):
    p1 = [2 * x + 4 * p * ((x * x) % p) for x in range(p)]
    p2 = [1 + 2 * x + 4 * p * ((2 * x * x) % p) for x in range(p)]
    return sorted(p1 + p2), 4 * p * p


def greedy_sidon(D, rng=None):
    order = list(range(D))
    if rng is not None:
        rng.shuffle(order)
    S, diffs = [], set()
    for x in order:
        ok = True
        for a in S:
            if abs(x - a) in diffs:
                ok = False
                break
        if ok:
            for a in S:
                diffs.add(abs(x - a))
            S.append(x)
    return sorted(S)


def fft_radix2(a):
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2
    while length <= n:
        ang = -2j * math.pi / length
        wlen = cmath.exp(ang)
        half = length >> 1
        for i in range(0, n, length):
            w = 1 + 0j
            for k in range(half):
                u = a[i + k]
                v = a[i + k + half] * w
                a[i + k] = u + v
                a[i + k + half] = u - v
                w *= wlen
        length <<= 1
    return a


def max_nontrivial_dft_mod(elems, X):
    if not elems:
        return 0.0
    if X & (X - 1) == 0:
        arr = [0j] * X
        for e in elems:
            arr[e % X] += 1.0
        spec = fft_radix2(arr)
        return max(abs(spec[k]) for k in range(1, X))
    cnt = Counter(e % X for e in elems)
    items = list(cnt.items())
    W = [cmath.exp(-2j * math.pi * k / X) for k in range(X)]
    best = 0.0
    for xi in range(1, X):
        v = abs(sum(c * W[(e * xi) % X] for e, c in items))
        if v > best:
            best = v
    return best


def sample_arand(X, c, rng):
    return [n for n in range(1, X) if rng.random() < min(1.0, c / (2.0 * math.sqrt(n)))]


def build_greedy(X):
    b = B22Builder(X)
    for x in range(X):
        if b.can_add(x):
            b.add(x)
    return b


def probe_1():
    print("=== PROBE 1: S2(A0) SPECTRUM & BLOCKING MULTIPLICITY KURTOSIS (70/30 SPLIT) ===")
    print(f"{'Model':<16} {'X':>5} {'|A0|':>4} {'|S20|':>5} {'mu':>6} {'z_emp':>6} {'z_Poi':>6} "
          f"{'k4/Poi':>7} {'|S2^|/rt':>8} {'|S2^|/|S|':>9} {'A1_hit':>6}")
    rng = random.Random(15801)
    p = 23
    S_bc, M_bc = bose_chowla_sidon(p)
    A_bc = [2 * s for s in S_bc] + [2 * s + 1 for s in S_bc]
    A_p12, X_p12 = make_p1p2(p)
    b_gr = build_greedy(4096)
    assert_b22(b_gr.A, "Probe1 Greedy")
    c_gr = len(b_gr.A) / math.sqrt(4096)
    A_rnd = sample_arand(4096, c_gr, rng)

    cases = [
        ("2S u 2S+1 (BC)", A_bc, 2 * M_bc, True),
        ("P1uP2 (N,p=23)", A_p12, X_p12, True),
        ("Greedy (4096)", b_gr.A, 4096, True),
        ("A_rand(match)", A_rnd, 4096, False),
    ]
    for name, A, X, is_b22 in cases:
        A0 = [a for a in A if rng.random() < 0.7]
        A0_set = set(A0)
        A1 = [a for a in A if a not in A0_set]
        r0 = Counter()
        for i, ai in enumerate(A0):
            for j in range(i, len(A0)):
                r0[ai + A0[j]] += 1
        S20 = [s for s, v in r0.items() if v >= 2]
        m = [0] * X
        for s in S20:
            for a in A0:
                x = s - a
                if 0 <= x < X:
                    m[x] += 1
        mu = sum(m) / X
        z_emp = sum(1 for v in m if v == 0) / X
        z_poi = math.exp(-mu)
        m4 = sum((v - mu) ** 4 for v in m) / X
        poi4 = mu + 3.0 * mu * mu
        k4_ratio = m4 / poi4 if poi4 > 0 else 0.0
        a1_hit = sum(1 for b in A1 if m[b] > 0)
        if is_b22:
            assert a1_hit == 0, f"A1 hit S2(A0)-A0 in {name}"
        fmax = max_nontrivial_dft_mod(S20, X)
        f_rt = fmax / math.sqrt(len(S20)) if S20 else 0.0
        f_lin = fmax / len(S20) if S20 else 0.0
        print(f"{name:<16} {X:5d} {len(A0):4d} {len(S20):5d} {mu:6.3f} {z_emp:6.3f} {z_poi:6.3f} "
              f"{k4_ratio:7.2f} {f_rt:8.2f} {f_lin:9.3f} {a1_hit:6d}")


def probe_2():
    print("\n=== PROBE 2: DYADIC 6-TUPLE KILL MATRIX & S1-HALF VS S2-HALF WALL ===")
    print(f"{'Model':<16} {'X':>5} {'|A0|':>4} {'|A1|':>4} {'blkS2%':>7} {'covS1%':>7} "
          f"{'Pure0':>6} {'S2xCr':>6} {'S1xCr2':>6} {'Cr3':>6} {'TopMx':>6}")
    rng = random.Random(15802)
    for X in (4096, 16384):
        b_gr = build_greedy(X)
        c_gr = len(b_gr.A) / math.sqrt(X)
        models = [
            ("Greedy", b_gr.A),
            ("A_rand(match)", sample_arand(X, c_gr, rng)),
            ("A_rand(c=1.0)", sample_arand(X, 1.0, rng)),
        ]
        half = X // 2
        for name, A in models:
            A0 = [a for a in A if a < half]
            A1 = [a for a in A if a >= half]
            c00, c01, c11 = Counter(), Counter(), Counter()
            for i, a in enumerate(A0):
                for j in range(i, len(A0)):
                    c00[a + A0[j]] += 1
            for a in A0:
                for b in A1:
                    c01[a + b] += 1
            for i, a in enumerate(A1):
                for j in range(i, len(A1)):
                    c11[a + A1[j]] += 1

            s20 = [s for s, v in c00.items() if v >= 2]
            blk = bytearray(half)
            for s in s20:
                for a in A0:
                    y = s - a
                    if half <= y < X:
                        blk[y - half] = 1
            blk_pct = 100.0 * sum(blk) / half
            cov_s1 = 100.0 * sum(1 for s in c00 if half <= s < X) / half

            pure0 = s2xcr = s1xcr2 = cr3 = topmx = 0
            all_s = set(c00) | set(c01) | set(c11)
            for s in all_s:
                n0, n1, n2 = c00[s], c01[s], c11[s]
                if n0 + n1 + n2 < 3:
                    continue
                pure0 += math.comb(n0, 3)
                s2xcr += math.comb(n0, 2) * n1
                s1xcr2 += n0 * math.comb(n1, 2)
                cr3 += math.comb(n1, 3)
                tot = math.comb(n0 + n1 + n2, 3)
                topmx += tot - (math.comb(n0, 3) + math.comb(n0, 2) * n1
                                + n0 * math.comb(n1, 2) + math.comb(n1, 3))
            print(f"{name:<16} {X:5d} {len(A0):4d} {len(A1):4d} {blk_pct:6.1f}% {cov_s1:6.1f}% "
                  f"{pure0:6d} {s2xcr:6d} {s1xcr2:6d} {cr3:6d} {topmx:6d}")


def run_pool_process(X, stream, pool_k):
    b = B22Builder(X)
    pool = []
    idx = 0
    n = len(stream)
    while True:
        pool = [c for c in pool if b.can_add(c)]
        while len(pool) < pool_k and idx < n:
            cand = stream[idx]
            idx += 1
            if b.can_add(cand):
                pool.append(cand)
        if not pool:
            break
        if pool_k == 1:
            best = pool[0]
        else:
            best = min(pool, key=b.new_s2_cost)
        b.add(best)
    return b


def probe_3():
    print("\n=== PROBE 3: SEQUENTIAL NIBBLE & ACHLIOPTAS ANTI-SATURATION (X=32768) ===")
    print(f"{'Process':<16} {'|A(2k)|':>7} {'|A(8k)|':>7} {'|A(32k)|':>8} "
          f"{'|A|/rtX':>8} {'alpha':>6} {'|S2|/X':>7} {'blk%':>6}")
    X = 32768
    rng = random.Random(15803)
    seq = list(range(X))
    shuf1 = seq[:]
    rng.shuffle(shuf1)
    shuf2 = seq[:]
    rng.shuffle(shuf2)

    runs = [
        ("Greedy", run_pool_process(X, seq, 1)),
        ("RandNibble", run_pool_process(X, shuf1, 1)),
        ("AntiSat-W16", run_pool_process(X, seq, 16)),
        ("Achlioptas-K8", run_pool_process(X, shuf2, 8)),
    ]
    for name, b in runs:
        assert_b22(b.A, f"Probe3 {name}")
        A = sorted(b.A)
        a2k = sum(1 for x in A if x < 2048)
        a8k = sum(1 for x in A if x < 8192)
        a32k = len(A)
        alpha = math.log(a32k / a8k) / math.log(4.0) if a8k > 0 else 0.0
        blk_pct = 100.0 * sum(b.blocked) / X
        print(f"{name:<16} {a2k:7d} {a8k:7d} {a32k:8d} "
              f"{a32k/math.sqrt(X):8.3f} {alpha:6.3f} {len(b.s2)/X:7.4f} {blk_pct:5.1f}%")


def probe_4():
    print("\n=== PROBE 4A: MULTI-SCALE STITCHED P1uP2 EPOCHS (p=5,11,23,47,97) ===")
    print(f"{'Mode':<11} {'p':>3} {'EpochEnd':>8} {'Raw':>4} {'Kept':>4} {'Surv%':>6} "
          f"{'Cum|A|':>6} {'|A|/rtX':>8} {'maxFd':>5}")
    rng = random.Random(15804)
    primes = [5, 11, 23, 47, 97]
    for mode in ("Contig", "RandShift"):
        total_span = sum(4 * p * p for p in primes) + 2000
        b = B22Builder(total_span)
        offset = 0
        for p in primes:
            if mode == "RandShift":
                offset += rng.randint(1, 300)
            pts, width = make_p1p2(p)
            kept = 0
            for x in pts:
                val = offset + x
                if b.can_add(val):
                    b.add(val)
                    kept += 1
            offset += width
            print(f"{mode:<11} {p:3d} {offset:8d} {len(pts):4d} {kept:4d} "
                  f"{100.0*kept/len(pts):5.1f}% {len(b.A):6d} "
                  f"{len(b.A)/math.sqrt(offset):8.3f} {max_fiber(b.A):5d}")
        assert_b22(b.A, f"Probe4A {mode}")

    print("\n=== PROBE 4B: FIXED VS VARYING TEMPLATE UNBOUNDED JITTER (X=65536) ===")
    print(f"{'Variant':<20} {'Raw':>4} {'Kept':>4} {'Surv%':>6} {'|A|/rtX':>8} "
          f"{'|S2|/X':>7} {'maxFd':>5}")
    X = 65536
    m0, D, M_B = 512, 256, 128
    B = greedy_sidon(M_B, rng)
    H_fixed = greedy_sidon(D, rng)
    taus = {blk: rng.randint(0, m0 - D) for blk in B}

    variants = [
        ("FixedH_NoJitter", [(m0 * blk + h) for blk in B for h in H_fixed]),
        ("FixedH_UnbdJitter", [(m0 * blk + taus[blk] + h) for blk in B for h in H_fixed]),
        ("VarH_UnbdJitter", [(m0 * blk + taus[blk] + h)
                             for blk in B for h in greedy_sidon(D, rng)]),
    ]
    for name, raw in variants:
        raw = sorted(set(x for x in raw if x < X))
        b = B22Builder(X)
        for x in raw:
            if b.can_add(x):
                b.add(x)
        assert_b22(b.A, f"Probe4B {name}")
        print(f"{name:<20} {len(raw):4d} {len(b.A):4d} {100.0*len(b.A)/len(raw):5.1f}% "
              f"{len(b.A)/math.sqrt(X):8.3f} {len(b.s2)/X:7.4f} {max_fiber(b.A):5d}")


if __name__ == "__main__":
    t0 = time.time()
    probe_1()
    probe_2()
    probe_3()
    probe_4()
    print(f"\nAll probes finished & B2[2]-verified in {time.time() - t0:.2f}s")
