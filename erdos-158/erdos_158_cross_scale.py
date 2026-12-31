import math
from collections import Counter

def is_b22_stats(A):
    counts = Counter()
    s = sorted(A)
    max_r = 0
    bad_sums = 0
    for i in range(len(s)):
        si = s[i]
        for j in range(i, len(s)):
            v = si + s[j]
            c = counts[v] + 1
            counts[v] = c
            if c > max_r:
                max_r = c
            if c == 3:
                bad_sums += 1
    return max_r, bad_sums, counts

def greedy_sidon(limit, start=0):
    A, sums = [], set()
    for x in range(start, limit + 1):
        if 2 * x in sums:
            continue
        if any(a + x in sums for a in A):
            continue
        for a in A:
            sums.add(a + x)
        sums.add(2 * x)
        A.append(x)
    return A

def diff_mult(A):
    s = sorted(A)
    d = Counter()
    for i in range(len(s)):
        for j in range(i + 1, len(s)):
            d[s[j] - s[i]] += 1
    return d

# Exact Singer sets mod q^2 + q + 1
SINGER = {
    2: (7, [0, 1, 3]),
    3: (13, [0, 1, 3, 9]),
    4: (21, [0, 1, 4, 14, 16]),
    5: (31, [0, 1, 3, 8, 12, 18]),
    7: (57, [0, 1, 3, 13, 32, 36, 43, 52]),
}

print("=== Cross-Scale Packing: A1 = m1*B1 + H1 and A2 = m2*B2 + H2 inside [0, X] ===")
# Test 1: Same range [0, X], adjacent dyadic scales m1=13 (h=4), m2=21 (h=5)
X = 3000
m1, H1 = SINGER[3]
m2, H2 = SINGER[4]
B1 = greedy_sidon(X // m1)
B2 = greedy_sidon(X // m2)
A1 = [m1 * b + h for b in B1 for h in H1 if m1 * b + h < X]
A2 = [m2 * b + h for b in B2 for h in H2 if m2 * b + h < X]

# Check overlap of A1, A2, and difference overlaps
U = sorted(set(A1) | set(A2))
max_r, bad_sums, _ = is_b22_stats(U)
d1 = diff_mult(A1)
d2 = diff_mult(A2)
shared_d = sorted(d for d in d1 if d in d2 and d1[d] >= 2 and d2[d] >= 2)
cross_rects = sum(d1[d] * d2[d] for d in d1 if d in d2)
print(f"Test 1 (unshifted, m1=13, m2=21, X={X}):")
print(f"  |A1|={len(A1)}, |A2|={len(A2)}, |A1∩A2|={len(set(A1)&set(A2))}, |U|={len(U)}")
print(f"  max r_{'{U+U}'}={max_r}, #sums with r>=3: {bad_sums}")
print(f"  shared heavy diffs (r1,r2 >= 2): {len(shared_d)}, sum(r1*r2)={cross_rects}")

# Test 2: Can we avoid cross-sum collisions by keeping A1 in [0, X/2] and A2 in [X/2, X]
# AND making H2's differences avoid H1's differences (mod 1)?
print("\nTest 2 (disjoint intervals A1 ⊆ [0, X/2], A2 ⊆ [X/2, X], greedy shift on H2):")
A1_half = [a for a in A1 if a < X // 2]
_, _, c1 = is_b22_stats(A1_half)
for shift in [0, 1, 2, 3, 5, 7, 11]:
    A2_half = [X // 2 + shift + m2 * b + h for b in B2 for h in H2 if X // 2 + shift + m2 * b + h < X]
    U2 = sorted(set(A1_half) | set(A2_half))
    mr, bs, _ = is_b22_stats(U2)
    dd1, dd2 = diff_mult(A1_half), diff_mult(A2_half)
    # Count exact sum-3 collisions caused by A1 + A2 vs A1+A1 or A2+A2
    print(f"  shift={shift:2d}: |A1|={len(A1_half)}, |A2|={len(A2_half)}, max_r={mr}, bad_sums={bs}, shared_diffs={len(set(dd1)&set(dd2))}")

# Test 3: Greedy deletion to repair A1 ∪ A2 to strict B2[2]: how much of A2 survives?
print("\nTest 3 (greedy repair keeping ALL of A1_half, inserting A2_half in order):")
A_rep = list(A1_half)
s1, s2 = set(), set()
for i in range(len(A_rep)):
    for j in range(i, len(A_rep)):
        v = A_rep[i] + A_rep[j]
        if v in s1: s2.add(v)
        else: s1.add(v)
A2_half = [X // 2 + m2 * b + h for b in B2 for h in H2 if X // 2 + m2 * b + h < X]
kept = 0
for x in A2_half:
    if 2 * x in s2 or any(a + x in s2 for a in A_rep):
        continue
    for a in A_rep:
        v = a + x
        if v in s1: s2.add(v)
        else: s1.add(v)
    v = 2 * x
    if v in s1: s2.add(v)
    else: s1.add(v)
    A_rep.append(x)
    kept += 1
mr_rep, bs_rep, _ = is_b22_stats(A_rep)
print(f"  A1_half={len(A_rep)-kept}, A2_half={len(A2_half)}, kept from A2_half={kept} ({100*kept/len(A2_half):.1f}%), |U_rep|={len(A_rep)} ({len(A_rep)/math.sqrt(X):.2f}*sqrt(X)), max_r={mr_rep}")

# Test 4: Can H2 stay completely disjoint from H1 in differences when m2 = 2*m1?
# Notice if H2 = 2 * H1_big (even diffs only) while H1 has odd diffs... no, H1-H1 has even diffs too!
# Check the EXACT survival rate of BOTH A1 and A2 when A1 uses m1=13, A2 uses m2=21 in [0, X]
# and compare E_pair(N1)/N1 and E_pair(N2)/N2 simultaneously!
def e_pair_over_n(A, N):
    rd = diff_mult(A)
    return (2.0 / (N * N)) * sum((N - d) * c for d, c in rd.items() if d < N)

print(f"  E_pair(N=26)/26 = {e_pair_over_n(A_rep, 26):.3f} (vs A1 alone: {e_pair_over_n(A1_half, 26):.3f})")
print(f"  E_pair(N=42)/42 = {e_pair_over_n(A_rep, 42):.3f} (vs A2 alone: {e_pair_over_n(A2_half, 42):.3f})")
