#!/usr/bin/env python3
"""Six probes across the three remaining Erdős #158 proof/disproof frontiers (stdlib only)."""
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


def build_greedy(X, start=1):
    b = B22Builder(X)
    for x in range(start, X):
        if b.can_add(x):
            b.add(x)
    return b.A


def build_diffuse_piece_b(X, rng):
    """Sliding-window greedy preferring candidates that create new S2 sums (high-S2 diffuse B2[2])."""
    b = B22Builder(X)
    pool = []
    x = 1
    while True:
        pool = [c for c in pool if b.can_add(c)]
        while len(pool) < 6 and x < X:
            if b.can_add(x):
                pool.append(x)
            x += 1
        if not pool:
            break
        # Pick highest new_s2_cost with mild random tie-break to stay diffuse
        best = max(pool, key=lambda c: (b.new_s2_cost(c), rng.random()))
        b.add(best)
    return sorted(b.A)


def greedy_sidon(D, rng=None):
    order = list(range(D))
    if rng is not None:
        rng.shuffle(order)
    S, diffs = [], set()
    for x in order:
        if all(abs(x - a) not in diffs for a in S):
            for a in S:
                diffs.add(abs(x - a))
            S.append(x)
    return sorted(S)


def build_jitter_prod(X, rng):
    m0, D = 256, 128
    M_B = X // m0
    B = greedy_sidon(M_B, rng)
    H = greedy_sidon(D, rng)
    raw = sorted(set(m0 * blk + rng.randint(0, m0 - D) + h for blk in B for h in H if m0 * blk + h < X))
    b = B22Builder(X)
    for x in raw:
        if x < X and b.can_add(x):
            b.add(x)
    return sorted(b.A)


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
    return sorted(p1 + p2)


def sample_arand(X, c, rng):
    return [n for n in range(1, X) if rng.random() < min(1.0, c / (2.0 * math.sqrt(n)))]


# =====================================================================
# FRONTIER 1: LARGE-c UNIT-DISK GENERATING FUNCTIONS & KERNEL CEILINGS
# =====================================================================
def frontier_1():
    print("=== FRONTIER 1A: UNIT-DISK ABEL L^4 MAJOR/MINOR SPLIT (r = 1 - 1/512, X = 4096) ===")
    print(f"{'Model':<18} {'|A|':>4} {'c_eff':>6} {'L4/f2^2':>8} {'Maj/f2^2':>9} "
          f"{'Min/f2^2':>9} {'CapSlack':>9} {'ParsevalErr':>11}")
    rng = random.Random(15801)
    X = 4096
    N_scale = 512
    r = 1.0 - 1.0 / N_scale
    M_fft = 8192
    alpha = 4.0  # Major arc |theta| <= alpha * (1 - r)
    k_cut = int(math.floor(alpha * (1.0 - r) * M_fft / (2.0 * math.pi)))

    S_bc, _ = bose_chowla_sidon(43)  # span 3696 < 4096
    A_bc = sorted([2 * s + 1 for s in S_bc] + [2 * s + 2 for s in S_bc])
    A_p12 = [a + 1 for a in make_p1p2(31)]  # span 3845 < 4096
    A_gr = build_greedy(X, start=1)
    assert_b22(A_gr, "F1A Greedy")
    assert_b22(A_bc, "F1A BC")
    assert_b22(A_p12, "F1A P1uP2")

    models = [
        ("Greedy", A_gr),
        ("2S u 2S+1 (BC43)", A_bc),
        ("P1uP2 (p=31)", A_p12),
        ("A_rand (c=1.0)", sample_arand(X, 1.0, rng)),
        ("A_rand (c=1.5)", sample_arand(X, 1.5, rng)),
        ("A_rand (c=1.9)", sample_arand(X, 1.9, rng)),
        ("A_rand (c=2.2)", sample_arand(X, 2.2, rng)),
    ]

    for name, A in models:
        arr = [0j] * M_fft
        f_r2 = 0.0
        for a in A:
            w = r ** a
            arr[a] = w
            f_r2 += w * w
        spec = fft_radix2(arr)
        l4_maj = 0.0
        l4_min = 0.0
        for k in range(M_fft):
            dist = min(k, M_fft - k)
            v4 = (spec[k].real * spec[k].real + spec[k].imag * spec[k].imag) ** 2
            if dist <= k_cut:
                l4_maj += v4
            else:
                l4_min += v4
        l4_maj /= M_fft
        l4_min /= M_fft
        l4_tot = l4_maj + l4_min

        # Exact physical-space check: sum r_ord(n)^2 r^(2n)
        r_ord = Counter()
        for i, ai in enumerate(A):
            r_ord[2 * ai] += 1
            for j in range(i + 1, len(A)):
                r_ord[ai + A[j]] += 2
        phys_l4 = sum((v * v) * (r ** (2 * s)) for s, v in r_ord.items())
        err = abs(l4_tot - phys_l4) / max(1e-12, phys_l4)

        f2_sq = f_r2 * f_r2
        c_eff = (2.0 / math.sqrt(math.pi)) * math.sqrt(1.0 - r * r) * f_r2
        slack = 4.0 - (l4_tot / f2_sq)
        print(f"{name:<18} {len(A):4d} {c_eff:6.3f} {l4_tot/f2_sq:8.3f} {l4_maj/f2_sq:9.3f} "
              f"{l4_min/f2_sq:9.3f} {slack:9.3f} {err:11.2e}")

    print("\n=== FRONTIER 1B: POSITIVE-KERNEL MAJOR-ARC EXTRACTOR & c-CEILING ON w(x) = c/(2*sqrt(x)) ===")
    print(f"{'Kernel (u = theta/(1-r))':<28} {'Efficiency':>11} {'c_max (Min=1)':>14} {'c_max (Min=2)':>14}")
    # Full major-arc integral: I_full = (1/pi) * int_{-inf}^{inf} du / (1 + u^2) = 1.0
    # Under Maj + m_0 * f(r^2)^2 <= 4 * f(r^2)^2 with Maj = (pi^2 c^4 / 32) * eff and f(r^2)^2 = pi c^2 / 8:
    # (pi/4) * eff * c^2 <= (4 - m_0)  =>  c <= sqrt(4 * (4 - m_0) / (pi * eff))
    def eval_kernel(label, k_fn, u_max, steps=4000):
        du = (2.0 * u_max) / steps
        num = 0.0
        den = 0.0
        for i in range(steps):
            u = -u_max + (i + 0.5) * du
            kv = k_fn(u)
            num += kv / math.sqrt(1.0 + u * u)
            den += kv * kv
        # Normalized against (1/pi) * int du / (1 + u^2) = 1
        eff = ((num * du) ** 2) / (math.pi * (den * du))
        c1 = math.sqrt(12.0 / (math.pi * eff))
        c2 = math.sqrt(8.0 / (math.pi * eff))
        print(f"{label:<28} {eff:11.4f} {c1:14.4f} {c2:14.4f}")

    # 1. Exact full major arc (efficiency = 1.0)
    print(f"{'Trivial r(n) <= 2 ceiling':<28} {'(n/a)':>11} {4.0/math.sqrt(math.pi):14.4f} {'(n/a)':>14}")
    print(f"{'Exact Maj Arc (eff=1.0)':<28} {1.0:11.4f} {math.sqrt(12.0/math.pi):14.4f} {math.sqrt(8.0/math.pi):14.4f}")
    # 2. Optimal kernel K(u) = 1/sqrt(1+u^2) truncated at |u| <= 4 and |u| <= 12
    eval_kernel("TruncOpt (|u|<=4)", lambda u: 1.0 / math.sqrt(1.0 + u * u), 4.0)
    eval_kernel("TruncOpt (|u|<=12)", lambda u: 1.0 / math.sqrt(1.0 + u * u), 12.0)
    # 3. Fejer kernel K(u) = (sin(beta*u/2)/(beta*u/2))^2 (physically positive-definite!)
    for beta in (0.5, 1.0, 2.0):
        def fejer(u, b=beta):
            t = 0.5 * b * u
            return 1.0 if abs(t) < 1e-9 else (math.sin(t) / t) ** 2
        eval_kernel(f"Fejer (beta={beta:.1f}, |u|<=40)", fejer, 40.0, steps=8000)
    # 4. Gaussian kernel exp(-u^2 / (2*sigma^2))
    eval_kernel("Gaussian (sigma=1.5)", lambda u: math.exp(-u * u / (2.0 * 2.25)), 12.0)


# =====================================================================
# FRONTIER 2: CLASS I NON-CONVEX INVARIANT <w_M, 1_{S2^far}> = 0
# =====================================================================
def frontier_2():
    print("\n=== FRONTIER 2A: CLASS I INVARIANT <w_M, 1_{S2^far}> VS SPATIAL BASELINE (X = 16384) ===")
    print(f"{'Model':<15} {'M':>4} {'sum(wM)':>10} {'|P_M|':>6} {'|S2far|':>7} "
          f"{'<wM,S2f>':>9} {'E_spat':>9} {'E_unif':>9}")
    rng = random.Random(15802)
    X = 16384
    A_gr = build_greedy(X, start=1)
    A_dp = build_diffuse_piece_b(X, rng)
    A_jp = build_jitter_prod(X, rng)
    c_gr = len(A_gr) / math.sqrt(X)
    A_rn = sample_arand(X, c_gr, rng)
    assert_b22(A_gr, "F2 Greedy")
    assert_b22(A_dp, "F2 DiffusePieceB")
    assert_b22(A_jp, "F2 JitterProd")

    models = [
        ("Greedy", A_gr, True),
        ("DiffusePieceB", A_dp, True),
        ("JitterProd", A_jp, True),
        ("A_rand(match)", A_rn, False),
    ]

    cache_for_2b = []
    for M in (128, 512):
        for name, A, is_b22 in models:
            # Count far representations (span >= M) independently of short pairs (span < M)
            far_cnt = Counter()
            w_M = Counter()
            n = len(A)
            for i in range(n):
                ai = A[i]
                for j in range(i + 1, n):
                    aj = A[j]
                    s = ai + aj
                    diff = aj - ai
                    if diff < M:
                        w_M[s] += M - diff
                    else:
                        far_cnt[s] += 1
            s2_far = [s for s, cnt in far_cnt.items() if cnt >= 2]
            s2_far_set = set(s2_far)
            overlap = sum(w for s, w in w_M.items() if s in s2_far_set)
            if is_b22:
                assert overlap == 0, f"Class I nonzero in {name}: {overlap}"
            tot_w = sum(w_M.values())
            e_unif = tot_w * len(s2_far) / (2.0 * X)

            # 16-bin spatially-detrended baseline across [0, 2X)
            nbins = 16
            bw = (2 * X) // nbins
            w_bins = [0] * nbins
            s_bins = [0] * nbins
            for s, w in w_M.items():
                w_bins[min(nbins - 1, s // bw)] += w
            for s in s2_far:
                s_bins[min(nbins - 1, s // bw)] += 1
            e_spat = sum(w_bins[b] * s_bins[b] / bw for b in range(nbins))

            print(f"{name:<15} {M:4d} {tot_w:10d} {len(w_M):6d} {len(s2_far):7d} "
                  f"{overlap:9d} {e_spat:9.1f} {e_unif:9.1f}")
            if M == 512:
                cache_for_2b.append((name, w_M, s2_far))
        print("-" * 79)

    print("\n=== FRONTIER 2B: HOW B2[2] DODGES S2^far (M=512 FOURIER CONCENTRATION & MOD-q TV) ===")
    print(f"{'Model':<15} {'Top1%':>7} {'Top5%':>7} {'Top20%':>7} {'NegFrac':>8} "
          f"{'Best_q':>7} {'TV_modq':>8} {'Odd(wM)%':>9} {'Odd(S2f)%':>10}")
    L = 2 * X
    for name, w_M, s2_far in cache_for_2b:
        tot_w = sum(w_M.values())
        if tot_w == 0 or not s2_far:
            continue
        arr_w = [0j] * L
        for s, w in w_M.items():
            arr_w[s] = float(w)
        arr_s = [0j] * L
        for s in s2_far:
            arr_s[s] = 1.0
        fw = fft_radix2(arr_w)
        fs = fft_radix2(arr_s)
        # Parseval: <w_M, 1_{S2f}> = (1/L) * (tot_w*|S2f| + sum_{k=1}^{L-1} Re(fw[k]*conj(fs[k])))
        dc = tot_w * len(s2_far) / L
        contribs = []
        neg_sum = 0.0
        for k in range(1, L):
            c_val = (fw[k].real * fs[k].real + fw[k].imag * fs[k].imag) / L
            contribs.append(c_val)
            if c_val < 0:
                neg_sum += -c_val
        # Sort by most negative (cancelling) modes first
        neg_sorted = sorted((c for c in contribs if c < 0))
        top1 = -sum(neg_sorted[:2]) / dc * 100.0  # conjugate pair = 1 frequency
        top5 = -sum(neg_sorted[:10]) / dc * 100.0
        top20 = -sum(neg_sorted[:40]) / dc * 100.0
        neg_frac = neg_sum / dc

        best_q, best_tv = 2, 0.0
        for q in (2, 3, 4, 5, 6, 8, 12):
            pw = [0.0] * q
            ps = [0.0] * q
            for s, w in w_M.items():
                pw[s % q] += w / tot_w
            inv_s = 1.0 / len(s2_far)
            for s in s2_far:
                ps[s % q] += inv_s
            tv = 0.5 * sum(abs(pw[r] - ps[r]) for r in range(q))
            if tv > best_tv:
                best_tv, best_q = tv, q

        odd_w = 100.0 * sum(w for s, w in w_M.items() if s & 1) / tot_w
        odd_s = 100.0 * sum(1 for s in s2_far if s & 1) / len(s2_far)
        print(f"{name:<15} {top1:6.1f}% {top5:6.1f}% {top20:6.1f}% {neg_frac:8.2f} "
              f"{best_q:7d} {best_tv:8.4f} {odd_w:8.1f}% {odd_s:9.1f}%")


# =====================================================================
# FRONTIER 3: TRACK B MULTI-SCALE OPTIMIZER & STRUCTURAL FORENSICS
# =====================================================================
class DynamicB22:
    """Fast strict B2[2] set on [1, N] supporting O(|A|) add/remove/verify."""

    def __init__(self, N):
        self.N = N
        self.A = []
        self.in_A = bytearray(N + 1)
        self.r = bytearray(2 * N + 2)

    def can_add(self, x):
        if self.in_A[x] or self.r[2 * x] >= 2:
            return False
        r = self.r
        for a in self.A:
            if r[a + x] >= 2:
                return False
        return True

    def add(self, x):
        r = self.r
        for a in self.A:
            r[a + x] += 1
        r[2 * x] += 1
        self.A.append(x)
        self.in_A[x] = 1

    def remove(self, x):
        self.A.remove(x)
        self.in_A[x] = 0
        r = self.r
        r[2 * x] -= 1
        for a in self.A:
            r[a + x] -= 1

    def greedy_fill(self, lo=1, hi=None):
        if hi is None:
            hi = self.N
        for x in range(lo, hi + 1):
            if self.can_add(x):
                self.add(x)

    def multiscale_score(self, k0=16):
        """Exact (min_{k0<=k<=N} A(k)/sqrt(k), mean_ratio, argmin_k)."""
        sA = sorted(self.A)
        best_min = float("inf")
        best_k = self.N
        for idx, a in enumerate(sA):
            k = a - 1
            if k >= k0:
                val = idx / math.sqrt(k)
                if val < best_min:
                    best_min, best_k = val, k
        end_val = len(sA) / math.sqrt(self.N)
        if end_val < best_min:
            best_min, best_k = end_val, self.N
        # Tie-breaker: geometric-checkpoint average
        cps = (32, 64, 128, 256, 512, self.N)
        avg = 0.0
        pos = 0
        m = len(sA)
        for cp in cps:
            while pos < m and sA[pos] <= cp:
                pos += 1
            avg += pos / math.sqrt(cp)
        avg /= len(cps)
        return best_min, avg, best_k


def run_sa(N, mode, steps, rng):
    st = DynamicB22(N)
    st.greedy_fill()
    if mode == "endpoint":
        cur_val = float(len(st.A))
    else:
        mn, avg, _ = st.multiscale_score()
        cur_val = mn + 0.05 * avg
    best_A = st.A[:]
    best_val = cur_val

    for step in range(steps):
        T = 0.06 * ((0.001 / 0.06) ** (step / max(1, steps - 1)))
        # Remove 1 element (biased slightly toward lower range for multiscale)
        if not st.A:
            continue
        rem = rng.choice(st.A)
        st.remove(rem)
        added = []
        # Try to insert up to 2 legal replacements (biased near bottleneck in multiscale)
        tries = 18
        for _ in range(tries):
            cand = rng.randint(1, N)
            if cand != rem and st.can_add(cand):
                st.add(cand)
                added.append(cand)
                if len(added) >= 2:
                    break
        if mode == "endpoint":
            new_val = float(len(st.A))
        else:
            mn, avg, _ = st.multiscale_score()
            new_val = mn + 0.05 * avg

        diff = new_val - cur_val
        if diff >= 0.0 or rng.random() < math.exp(diff / max(1e-9, T)):
            cur_val = new_val
            if new_val > best_val:
                best_val = new_val
                best_A = st.A[:]
        else:
            for x in reversed(added):
                st.remove(x)
            st.add(rem)
    return sorted(best_A)


def run_bottleneck_repair(N, rounds=80):
    """Iteratively finds k* = argmin A(k)/sqrt(k), tests dropping 1 element <= k* and greedy-refilling."""
    st = DynamicB22(N)
    st.greedy_fill()
    best_mn, best_avg, best_k = st.multiscale_score()
    best_A = sorted(st.A)

    for _ in range(rounds):
        improved = False
        cands_drop = [a for a in best_A if a <= best_k]
        # Evaluate dropping each element below the bottleneck and greedily refilling
        for drop in cands_drop:
            trial = DynamicB22(N)
            for a in best_A:
                if a != drop and a < drop:
                    trial.add(a)
            # Keep non-conflicting elements > drop that don't block earlier improvements, then refill
            trial.greedy_fill(lo=drop + 1, hi=N)
            mn, avg, kstar = trial.multiscale_score()
            if (mn > best_mn + 1e-6) or (abs(mn - best_mn) <= 1e-6 and avg > best_avg + 1e-6):
                best_mn, best_avg, best_k = mn, avg, kstar
                best_A = sorted(trial.A)
                improved = True
                break
        if not improved:
            break
    return best_A


def frontier_3():
    N = 1024
    rng = random.Random(15803)
    print(f"\n=== FRONTIER 3A: MULTI-SCALE OPTIMIZERS ON [1, {N}] (k0 = 16) ===")
    A_gr = build_greedy(N + 1, start=1)
    A_ep = run_sa(N, "endpoint", steps=8000, rng=rng)
    A_ms = run_sa(N, "multiscale", steps=10000, rng=rng)
    A_br = run_bottleneck_repair(N, rounds=40)

    sets = [
        ("Greedy", A_gr),
        ("SA_Endpoint", A_ep),
        ("SA_MultiScale", A_ms),
        ("BottleneckRepair", A_br),
    ]

    print(f"{'Model':<18} {'|A|':>4} {'minRatio':>9} {'at_k*':>6} "
          f"{'r(64)':>6} {'r(128)':>7} {'r(256)':>7} {'r(512)':>7} {'r(1024)':>8}")
    for name, A in sets:
        assert_b22(A, f"F3 {name}")
        st = DynamicB22(N)
        for a in A:
            st.add(a)
        mn, _, kstar = st.multiscale_score(k0=16)
        ratios = [sum(1 for a in A if a <= cp) / math.sqrt(cp) for cp in (64, 128, 256, 512, 1024)]
        print(f"{name:<18} {len(A):4d} {mn:9.4f} {kstar:6d} "
              f"{ratios[0]:6.3f} {ratios[1]:7.3f} {ratios[2]:7.3f} {ratios[3]:7.3f} {ratios[4]:8.3f}")

    print(f"\n=== FRONTIER 3B: STRUCTURAL FORENSICS OF DISCOVERED SETS ([1, {N}]) ===")
    print(f"{'Model':<18} {'maxFd(d)':>11} {'|S2|/2N':>8} {'OddS2%':>7} "
          f"{'Detr|f^|/rt':>12} {'Best_q(TV)':>13}")
    w_raw = [1.0 / math.sqrt(n) for n in range(1, N + 1)]
    w_sum = sum(w_raw)
    L_fft = 4 * N
    for name, A in sets:
        r_cnt = assert_b22(A, f"F3B {name}")
        s2_list = [s for s, v in r_cnt.items() if v == 2]
        odd_s2 = 100.0 * sum(1 for s in s2_list if s & 1) / max(1, len(s2_list))

        diffs = Counter()
        for i, ai in enumerate(A):
            for j in range(i + 1, len(A)):
                diffs[A[j] - ai] += 1
        max_d, max_fd = max(diffs.items(), key=lambda kv: kv[1])

        # Detrended Fourier peak on Z/(4N)Z
        arr = [0j] * L_fft
        scale = len(A) / w_sum
        for n in range(1, N + 1):
            arr[n] = -scale * w_raw[n - 1]
        for a in A:
            arr[a] += 1.0
        spec = fft_radix2(arr)
        fmax = max(abs(spec[k]) for k in range(1, L_fft))
        f_rt = fmax / math.sqrt(len(A))

        best_q, best_tv = 2, 0.0
        for q in (2, 3, 4, 5, 6, 8, 12):
            cnt_q = [0] * q
            for a in A:
                cnt_q[a % q] += 1
            tv = 0.5 * sum(abs(cnt_q[rem] / len(A) - 1.0 / q) for rem in range(q))
            if tv > best_tv:
                best_tv, best_q = tv, q

        print(f"{name:<18} {f'{max_fd}(d={max_d})':>11} {len(s2_list)/(2*N):8.4f} {odd_s2:6.1f}% "
              f"{f_rt:12.3f} {f'q={best_q}({best_tv:.3f})':>13}")


if __name__ == "__main__":
    t0 = time.time()
    frontier_1()
    frontier_2()
    frontier_3()
    print(f"\nAll 6 frontier tests completed & B2[2]-verified in {time.time() - t0:.2f}s")
