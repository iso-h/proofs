import math
from collections import Counter

def is_b22(A):
    counts = Counter()
    s = sorted(A)
    for i in range(len(s)):
        for j in range(i, len(s)):
            val = s[i] + s[j]
            counts[val] += 1
            if counts[val] > 2:
                return False, val
    return True, None

def greedy_b22(limit):
    A = []
    sums = set()
    sums2 = set()
    for x in range(limit + 1):
        ok = True
        new_sums = []
        # check 2x
        if (2 * x) in sums2:
            continue
        for a in A:
            s = a + x
            if s in sums2:
                ok = False
                break
        if ok:
            # commit
            for a in A:
                s = a + x
                if s in sums:
                    sums2.add(s)
                else:
                    sums.add(s)
            s = 2 * x
            if s in sums:
                sums2.add(s)
            else:
                sums.add(s)
            A.append(x)
    return A

def greedy_sidon(limit):
    A = []
    sums = set()
    for x in range(limit + 1):
        ok = True
        if 2 * x in sums:
            continue
        for a in A:
            if a + x in sums:
                ok = False
                break
        if ok:
            for a in A:
                sums.add(a + x)
            sums.add(2 * x)
            A.append(x)
    return A

def e_pair_over_n(A, N, M):
    X = M * N
    sub = [a for a in A if 0 <= a < X]
    rd = Counter()
    n = len(sub)
    for i in range(n):
        ai = sub[i]
        for j in range(i + 1, n):
            d = sub[j] - ai
            if d < N:
                rd[d] += 1
            else:
                break
    total = sum((N - d) * c for d, c in rd.items())
    return (2.0 / (N * N)) * total, len(sub), sum(rd.values()), max(rd.values()) if rd else 0

def analyze(name, A, scales):
    print(f"\n=== {name} (|A|={len(A)}, max={max(A) if A else 0}) ===")
    vals = []
    for N in scales:
        M = max(1, int(N / math.log(N)))
        X = M * N
        val, k, s_rd, mx = e_pair_over_n(A, N, M)
        ratio_log = val / math.log(N)
        ratio_sqrt = val / math.sqrt(N / math.log(N))
        vals.append(val)
        print(f"  N={N:4d}, M={M:3d}, X={X:6d}, k={k:4d}, max_rd={mx:3d}, E/N={val:7.3f}, E/(N log N)={ratio_log:.3f}, E/sqrt(N^3/log N)={ratio_sqrt:.3f}")
    print(f"  Mean E/N across {len(scales)} scales: {sum(vals)/len(vals):.3f}")

def singer_set_prime(q):
    # Simple greedy Sidon set mod m = q^2 + q + 1 (not always full q+1, use exact Singer for small primes)
    m = q * q + q + 1
    H = []
    diffs = set()
    for x in range(m):
        ok = True
        for h in H:
            d1 = (x - h) % m
            d2 = (h - x) % m
            if d1 in diffs or d2 in diffs:
                ok = False
                break
        if ok:
            for h in H:
                diffs.add((x - h) % m)
                diffs.add((h - x) % m)
            H.append(x)
    return m, H

# Known exact Singer sets mod q^2 + q + 1
SINGERS = {
    2: (7, [0, 1, 3]),
    3: (13, [0, 1, 3, 9]),
    4: (21, [0, 1, 4, 14, 16]),
    5: (31, [0, 1, 3, 8, 12, 18]),
    7: (57, [0, 1, 3, 13, 32, 36, 43, 52]),
}

X_max = 12000
scales = [8, 16, 32, 64, 128, 256]

# 1. Greedy B2[2]
G = greedy_b22(X_max)
analyze("Greedy B2[2]", G, scales)

# 2. Twin-Spike 3B U (3B+1)
B_base = greedy_sidon(X_max // 3)
TS = sorted([3 * b for b in B_base] + [3 * b + 1 for b in B_base])
analyze("Twin-Spike 3B U (3B+1)", TS, scales)

# 3. Single-scale Product Multi-Spike (q=7 -> m=57, h=8)
m, H = SINGERS[7]
B_ms = greedy_sidon(X_max // m)
MS = sorted([m * b + h for b in B_ms for h in H])
ok, bad = is_b22(MS[:200])
print(f"\nSingle-scale m=57, h=8 B2[2] prefix check (first 200): ok={ok}, bad={bad}")
analyze("Single-scale 57B + Singer(7)", MS, scales)

# 4. Stacked multi-scale B2[2]: place m_r * B_r + H_r in disjoint super-blocks [off_r, off_r + L_r]
# Use greedy insertion on top of multiple disjoint product blocks to guarantee strict B2[2]!
def stacked_product_blocks():
    configs = [
        (0, 7, 250),       # m=7, h=3 near 0..250 (spikes at d ~ 1..6)
        (400, 13, 1200),   # m=13, h=4 (spikes at d ~ 1..12)
        (2000, 21, 3500),  # m=21, h=5 (spikes at d ~ 1..20)
        (7000, 31, 6000),  # m=31, h=6 (spikes at d ~ 1..30)
    ]
    A = []
    sums = set()
    sums2 = set()
    def try_add(x):
        if 2 * x in sums2:
            return False
        for a in A:
            if a + x in sums2:
                return False
        for a in A:
            s = a + x
            if s in sums:
                sums2.add(s)
            else:
                sums.add(s)
        s = 2 * x
        if s in sums:
            sums2.add(s)
        else:
            sums.add(s)
        A.append(x)
        return True

    for offset, m_val, span in configs:
        q = {7: 2, 13: 3, 21: 4, 31: 5}[m_val]
        _, H_val = SINGERS[q]
        B_local = greedy_sidon(span // m_val)
        added = 0
        for b in B_local:
            for h in H_val:
                if try_add(offset + m_val * b + h):
                    added += 1
        print(f"  Stacked block offset={offset}, m={m_val}, h={len(H_val)}: added {added}/{len(B_local)*len(H_val)}")
    return sorted(A)

print("\nBuilding stacked multi-scale product blocks (strict B2[2] filter):")
ST = stacked_product_blocks()
analyze("Stacked Multi-Scale Product (filtered B2[2])", ST, scales)

# 5. Also compute exact multi-scale bound: 2 * sum_{d=1}^X r_d / d using global r_d vs per-scale r_d^(r)
print("\n=== Global sum(r_d / d) check ===")
for name, A in [("Greedy B2[2]", G), ("Twin-Spike", TS), ("57B+Singer(7)", MS), ("Stacked", ST)]:
    sub = sorted(a for a in A if a < X_max)
    rd = Counter()
    for i in range(len(sub)):
        for j in range(i + 1, len(sub)):
            rd[sub[j] - sub[i]] += 1
    s_global = sum(c / d for d, c in rd.items())
    l2 = sum(c * c for c in rd.values())
    cs_ub = math.sqrt(math.pi**2 / 6 * l2)
    print(f"  {name:18s}: k={len(sub):4d}, sum(r_d/d)={s_global:7.2f}, CS_ub={cs_ub:7.2f}, (4/R)*sum(r_d/d)={4*s_global/len(scales):6.2f}")
