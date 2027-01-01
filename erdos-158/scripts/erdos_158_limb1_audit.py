#!/usr/bin/env python3
"""Limb 1 Audit: Bohr sqrt(alpha) barrier, adaptive anti-phase dodging, and cross-scale diff cancellation."""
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


class B22Builder:
    def __init__(self, X):
        self.X = X
        self.A = []
        self.in_A = bytearray(X)
        self.r = bytearray(2 * X)
        self.s2 = []
        self.blocked = bytearray(X)

    def can_add(self, x):
        return (not self.in_A[x]) and (not self.blocked[x]) and (self.r[2 * x] < 2)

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
        wlen = cmath.exp(-2j * math.pi / length)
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


def test_1_bohr_threshold_and_detrended_parseval():
    print("=== TEST 1A: SINGLE-MODE B2[2] BOHR / COSET INCREMENT RATIO (c_new / c) ===")
    print(f"{'rho':>6} {'max_Bohr_arc':>14} {'q=2 coset':>11} {'q=3 coset':>11} {'q=4 coset':>11} {'Increment?':>12}")
    for rho in (0.10, 0.25, 0.366, 0.414, 0.50):
        # Max over alpha in (0, 0.99] of (alpha + (2*rho/pi)*sin(pi*alpha)) / sqrt(min(1, 2*alpha))
        max_arc = max(
            (a + (2.0 * rho / math.pi) * math.sin(math.pi * a)) / math.sqrt(min(1.0, 2.0 * a))
            for a in (k / 500.0 for k in range(1, 500))
        )
        c2 = (1.0 + rho) / math.sqrt(2.0)
        c3 = (1.0 + 2.0 * rho) / math.sqrt(3.0)
        c4 = (1.0 + 2.0 * rho) / math.sqrt(4.0)
        inc = "YES" if max(max_arc, c2, c3, c4) > 1.0001 else "NO"
        print(f"{rho:6.3f} {max_arc:14.4f} {c2:11.4f} {c3:11.4f} {c4:11.4f} {inc:>12}")

    print("\n=== TEST 1B: DETRENDED BALANCED-FUNCTION FOURIER BIAS ON [X/2, X) ===")
    print(f"{'Model':<20} {'X':>5} {'|B|':>4} {'||fB^||_inf':>11} {'rho=|f^|/|B|':>13} {'|f^|/rt|B|':>11} {'|U|/L':>7}")
    rng = random.Random(15811)
    X = 16384
    L = X // 2
    b_gr = B22Builder(X)
    for x in range(X):
        if b_gr.can_add(x):
            b_gr.add(x)
    c_gr = len(b_gr.A) / math.sqrt(X)

    # Drifting-cosine random model at gamma=0.25 (rho_j = 2^(-j/8)) and gamma=0.5 (rho=0.4)
    def sample_mod(X, c, gamma, rho_const=None):
        A = []
        for n in range(1, X):
            j = n.bit_length() - 1
            theta = ((j * 2654435761) & 0xFFFFFFFF) / 4294967296.0
            rho = rho_const if rho_const is not None else (2.0 ** (-j * (0.25 - 0.5 * gamma)))
            p = min(1.0, max(0.0, (c / (2.0 * math.sqrt(n))) * (1.0 + 2.0 * rho * math.cos(2.0 * math.pi * theta * n))))
            if rng.random() < p:
                A.append(n)
        return A

    models = [
        ("Greedy", b_gr.A),
        ("A_rand(unmod)", sample_mod(X, c_gr, 0.0, rho_const=0.0)),
        ("DriftCos(g=0.25)", sample_mod(X, c_gr, 0.25)),
        ("DriftCos(rho=0.40)", sample_mod(X, c_gr, 0.50, rho_const=0.40)),
    ]
    w_raw = [1.0 / math.sqrt(n) for n in range(L, X)]
    w_sum = sum(w_raw)

    for name, A in models:
        A0 = [a for a in A if a < L]
        B = [a for a in A if a >= L]
        # Compute blocking set M = (S2(A0) - A0) cap [L, X)
        r0 = Counter()
        for i, a in enumerate(A0):
            for j in range(i, len(A0)):
                r0[a + A0[j]] += 1
        s20 = [s for s, v in r0.items() if v >= 2]
        blk = bytearray(L)
        for s in s20:
            for a in A0:
                y = s - a
                if L <= y < X:
                    blk[y - L] = 1
        u_frac = 1.0 - (sum(blk) / L)

        # Detrended balanced function f_B = 1_B - w on Z/(4L)Z
        arr = [0j] * (4 * L)
        scale = len(B) / w_sum
        for idx in range(L):
            arr[idx] = -scale * w_raw[idx]
        for a in B:
            arr[a - L] += 1.0
        spec = fft_radix2(arr)
        fmax = max(abs(spec[k]) for k in range(1, 4 * L))
        rho_emp = fmax / len(B) if B else 0.0
        f_rt = fmax / math.sqrt(len(B)) if B else 0.0
        print(f"{name:<20} {X:5d} {len(B):4d} {fmax:11.2f} {rho_emp:13.4f} {f_rt:11.2f} {u_frac:7.3f}")


def test_2_adaptive_antiphase_dodging():
    print("\n=== TEST 2: FROZEN vs BLIND-DRIFT vs ADAPTIVE ANTI-PHASE BOHR DODGING (X=32768) ===")
    X = 32768
    rng = random.Random(15812)
    primes = [13, 17, 29, 37, 53, 71, 97, 131, 173, 229, 307, 409, 541, 719, 953]

    # 1. Greedy baseline
    b_gr = B22Builder(X)
    for x in range(X):
        if b_gr.can_add(x):
            b_gr.add(x)

    # 2. Frozen Bohr (n mod 64 < 32)
    b_fr = B22Builder(X)
    for x in range(X):
        if (x % 64) < 32 and b_fr.can_add(x):
            b_fr.add(x)

    # 3. Blind Drifting Bohr (fresh prime mod q_j per dyadic epoch, lower half)
    b_bd = B22Builder(X)
    for x in range(64):
        if b_bd.can_add(x):
            b_bd.add(x)
    for j in range(6, 15):
        lo, hi = 1 << j, 1 << (j + 1)
        q = primes[j]
        for x in range(lo, hi):
            if (x % q) < (q // 2) and b_bd.can_add(x):
                b_bd.add(x)

    # 4. Adaptive Anti-Phase Bohr Ordering + Half-Window Dodging
    def run_adaptive(restrict_half):
        b = B22Builder(X)
        for x in range(64):
            if b.can_add(x):
                b.add(x)
        epoch_stats = []
        for j in range(6, 15):
            lo, hi = 1 << j, 1 << (j + 1)
            L = hi - lo
            # Snapshot blocking indicator of current A on [lo, hi)
            arr = [complex(b.blocked[lo + k], 0.0) for k in range(L)]
            blk_cnt = sum(b.blocked[lo:hi])
            spec = fft_radix2(arr)
            # Peak nonzero frequency in [1, L//2]
            best_k, best_mag = 1, 0.0
            for k in range(1, L // 2 + 1):
                mag = abs(spec[k])
                if mag > best_mag:
                    best_mag, best_k = mag, k
            phi = cmath.phase(spec[best_k])
            # Score by cos(2*pi*best_k*t/L + phi); lowest = deepest anti-phase trough
            # Note DFT uses exp(-2*pi*i*k*t/L), so real part of spec[k]*exp(+2*pi*i*k*t/L) peaks where blocking peaks
            scored = []
            for t in range(L):
                val = math.cos(2.0 * math.pi * best_k * t / L + phi)
                if (not restrict_half) or (val <= 0.0):
                    scored.append((val, lo + t))
            scored.sort()
            before = len(b.A)
            for _, x in scored:
                if b.can_add(x):
                    b.add(x)
            if j >= 10:
                blk_bias = best_mag / blk_cnt if blk_cnt > 0 else 0.0
                epoch_stats.append((j, blk_cnt / L, blk_bias, len(b.A) - before))
        return b, epoch_stats

    b_ao, stats_ao = run_adaptive(restrict_half=False)
    b_ah, _ = run_adaptive(restrict_half=True)

    print(f"{'Strategy':<20} {'|A(2k)|':>7} {'|A(8k)|':>7} {'|A(32k)|':>8} {'|A|/rtX':>8} {'|S2|/X':>7}")
    for name, b in [
        ("Greedy", b_gr),
        ("FrozenBohr(64/32)", b_fr),
        ("BlindDriftBohr", b_bd),
        ("AdaptAntiPhaseOrd", b_ao),
        ("AdaptAntiPhaseHalf", b_ah),
    ]:
        assert_b22(b.A, name)
        A = sorted(b.A)
        a2k = sum(1 for x in A if x < 2048)
        a8k = sum(1 for x in A if x < 8192)
        a32k = len(A)
        print(f"{name:<20} {a2k:7d} {a8k:7d} {a32k:8d} {a32k/math.sqrt(X):8.3f} {len(b.s2)/X:7.4f}")

    print("\n  Blocking-set Fourier peak bias on epochs j=10..14 (AdaptAntiPhaseOrd):")
    for j, bfrac, bbias, added in stats_ao:
        print(f"    j={j:2d} (L={1<<j:5d}): pre-blk={100*bfrac:5.1f}%, peak|M^|/|M|={bbias:6.4f}, added={added}")


def test_3_cross_scale_diff_cancellation():
    print("\n=== TEST 3: CROSS-SCALE SHORT-DIFF ENERGY (d < 256) ON FROZEN VS DRIFTING MODULATION ===")
    print(f"{'Model':<24} {'|A|':>4} {'sum r(d)':>9} {'sum r(d)^2':>11} {'max r(d)':>9} {'var_ratio':>10}")
    rng = random.Random(15813)
    X, D, c = 65536, 256, 1.0

    def run_mod(mode):
        A = []
        for n in range(1, X):
            j = n.bit_length() - 1
            if mode == "unmod":
                mod = 1.0
            elif mode == "frozen_q3_0.4":
                mod = 1.0 + 0.8 * math.cos(2.0 * math.pi * n / 3.0)
            elif mode == "drift_g0.25":
                theta = ((j * 2654435761) & 0xFFFFFFFF) / 4294967296.0
                rho = 2.0 ** (-j * 0.125)
                mod = 1.0 + 2.0 * rho * math.cos(2.0 * math.pi * theta * n)
            elif mode == "drift_rho0.4":
                theta = ((j * 2654435761) & 0xFFFFFFFF) / 4294967296.0
                mod = 1.0 + 0.8 * math.cos(2.0 * math.pi * theta * n)
            p = min(1.0, max(0.0, (c / (2.0 * math.sqrt(n))) * mod))
            if rng.random() < p:
                A.append(n)
        in_A = set(A)
        rd = [sum(1 for a in A if (a + d) in in_A) for d in range(1, D)]
        return len(A), sum(rd), sum(v * v for v in rd), max(rd)

    base = run_mod("unmod")
    for label, mode in [
        ("A_rand (unmod)", "unmod"),
        ("FrozenMod (q=3,r=0.4)", "frozen_q3_0.4"),
        ("DriftMod (g=0.25)", "drift_g0.25"),
        ("DriftMod (r=0.40)", "drift_rho0.4"),
    ]:
        n, s1, s2, mx = base if mode == "unmod" else run_mod(mode)
        print(f"{label:<24} {n:4d} {s1:9d} {s2:11d} {mx:9d} {s2 / base[2]:10.3f}")


if __name__ == "__main__":
    t0 = time.time()
    test_1_bohr_threshold_and_detrended_parseval()
    test_2_adaptive_antiphase_dodging()
    test_3_cross_scale_diff_cancellation()
    print(f"\nLimb 1 audit completed in {time.time() - t0:.2f}s")
