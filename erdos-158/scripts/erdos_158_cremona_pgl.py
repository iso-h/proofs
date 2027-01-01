#!/usr/bin/env python3
"""
Cremona-PGL(3, q) Escape Audit in Z for Priority 2:
  A_1 = 2v * B_0 + B_0  subset [0, 2v^2)
  W_psi^Z = { 2v * x + psi((-x) mod v) : 0 <= x < v }  subset [0, 2v^2)

Tests:
  1. Strict integer verification: max_{s in Z} r_{A_1 + W_psi^Z}(s) == 2 for random psi in PGL(3, q).
  2. Internal additive structure of W_psi^Z in Z: max r_{W+W}(s), #Sidon violations, #B22 violations.
  3. Largest Sidon subset and largest B_2[2] subset of W_psi^Z in Z (greedy + local search),
     testing scaling against v^(2/3) = m^(1/3) and v^(4/5) = m^(2/5) vs v^(1/2) sqrt(ln v) = m^(1/4) sqrt(ln m).
  4. Search over PGL(3, q) for minimum internal max r_{W+W} (can any psi be natively Sidon or B_2[2]?).
"""
import math
import random
import time

def make_gf(q):
    if q in (2, 3, 5, 7, 11):
        add = [[(a + b) % q for b in range(q)] for a in range(q)]
        mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        return add, mul
    if q == 4:
        def m4(a, b):
            r = 0
            for i in range(2):
                if (b >> i) & 1:
                    r ^= (a << i)
            if r & 4:
                r ^= 0b111
            return r
        return [[a ^ b for b in range(4)] for a in range(4)], [[m4(a, b) for b in range(4)] for a in range(4)]
    if q == 8:
        def m8(a, b):
            r = 0
            for i in range(3):
                if (b >> i) & 1:
                    r ^= (a << i)
            for bit in (4, 3):
                if r & (1 << bit):
                    r ^= (0b1011 << (bit - 3))
            return r
        return [[a ^ b for b in range(8)] for a in range(8)], [[m8(a, b) for b in range(8)] for a in range(8)]
    if q == 9:
        def a9(a, b):
            return ((a % 3 + b % 3) % 3) + 3 * ((a // 3 + b // 3) % 3)
        def m9(a, b):
            a0, a1 = a % 3, a // 3
            b0, b1 = b % 3, b // 3
            return ((a0 * b0 - a1 * b1) % 3) + 3 * ((a0 * b1 + a1 * b0) % 3)
        return [[a9(a, b) for b in range(9)] for a in range(9)], [[m9(a, b) for b in range(9)] for a in range(9)]
    raise ValueError(q)

def gf_inv_table(q, mul):
    inv = [0] * q
    for a in range(1, q):
        for b in range(1, q):
            if mul[a][b] == 1:
                inv[a] = b
                break
    return inv

def norm_pt(vec, inv, mul):
    for c in vec:
        if c != 0:
            ic = inv[c]
            return (mul[vec[0]][ic], mul[vec[1]][ic], mul[vec[2]][ic])
    return None

def build_singer_pg(q):
    v = q * q + q + 1
    add, mul = make_gf(q)
    inv = gf_inv_table(q, mul)
    for c0 in range(1, q):
        for c1 in range(q):
            for c2 in range(q):
                x0, x1, x2 = 1, 0, 0
                D = []
                pts = []
                pt_to_idx = {}
                ok = True
                for k in range(v):
                    if k > 0 and x1 == 0 and x2 == 0:
                        ok = False
                        break
                    np = norm_pt((x0, x1, x2), inv, mul)
                    if np in pt_to_idx:
                        ok = False
                        break
                    pts.append(np)
                    pt_to_idx[np] = k
                    if x2 == 0:
                        D.append(k)
                    nx0 = mul[c0][x2]
                    nx1 = add[x0][mul[c1][x2]]
                    nx2 = add[x1][mul[c2][x2]]
                    x0, x1, x2 = nx0, nx1, nx2
                if ok and x1 == 0 and x2 == 0 and len(D) == q + 1 and len(pts) == v:
                    diffs = {(a - b) % v for a in D for b in D if a != b}
                    if len(diffs) == v - 1:
                        return v, D, pts, pt_to_idx, add, mul, inv
    raise RuntimeError(f"Singer failed for q={q}")

def random_gl3(q, add, mul, rng):
    while True:
        M = [[rng.randrange(q) for _ in range(3)] for _ in range(3)]
        # det via Sarrus in GF(q)
        def prod3(a, b, c):
            return mul[mul[a][b]][c]
        def neg(x):
            for y in range(q):
                if add[x][y] == 0:
                    return y
            raise RuntimeError
        pos = add[add[prod3(M[0][0], M[1][1], M[2][2])][prod3(M[0][1], M[1][2], M[2][0])]][prod3(M[0][2], M[1][0], M[2][1])]
        neg_t = add[add[prod3(M[0][2], M[1][1], M[2][0])][prod3(M[0][1], M[1][0], M[2][2])]][prod3(M[0][0], M[1][2], M[2][1])]
        det = add[pos][neg(neg_t)]
        if det != 0:
            return M

def mat_vec(M, u, add, mul):
    return (
        add[add[mul[M[0][0]][u[0]]][mul[M[0][1]][u[1]]]][mul[M[0][2]][u[2]]],
        add[add[mul[M[1][0]][u[0]]][mul[M[1][1]][u[1]]]][mul[M[1][2]][u[2]]],
        add[add[mul[M[2][0]][u[0]]][mul[M[2][1]][u[1]]]][mul[M[2][2]][u[2]]],
    )

def cremona_perm_Z(v, pts, pt_to_idx, add, mul, inv, M):
    """Returns W_psi^Z = [2*v*x + psi((-x) mod v) for x in range(v)]."""
    m0 = 2 * v
    W = []
    for x in range(v):
        z = (-x) % v
        img = norm_pt(mat_vec(M, pts[z], add, mul), inv, mul)
        y = pt_to_idx[img]
        W.append(m0 * x + y)
    return W

def check_cross_b22_Z(v, D, W):
    """Strictly verifies max_{s in Z} r_{A_1 + W}(s) where A_1 = 2v*D + D."""
    m0 = 2 * v
    A1 = [m0 * b + h for b in D for h in D]
    rc = {}
    max_r = 0
    for a in A1:
        for w in W:
            s = a + w
            c = rc.get(s, 0) + 1
            rc[s] = c
            if c > max_r:
                max_r = c
    return max_r

def internal_stats_Z(W):
    """Unordered pair sum multiplicities r_W(s) in Z (a <= b)."""
    Ws = sorted(W)
    n = len(Ws)
    rw = {}
    for i in range(n):
        wi = Ws[i]
        for j in range(i, n):
            s = wi + Ws[j]
            rw[s] = rw.get(s, 0) + 1
    max_r = max(rw.values()) if rw else 0
    gt1 = sum(1 for c in rw.values() if c >= 2)
    gt2 = sum(1 for c in rw.values() if c >= 3)
    return max_r, gt1, gt2

def max_b2g_subset_Z(W, cap, rng, restarts=8, ls_steps=200):
    """Find large B_2[cap] subset of W in Z via greedy + 1-out-k-in local search."""
    best = []
    for _ in range(restarts):
        order = list(W)
        rng.shuffle(order)
        S = []
        rw = {}
        for x in order:
            ok = rw.get(2 * x, 0) < cap
            if ok:
                for y in S:
                    if rw.get(x + y, 0) >= cap:
                        ok = False
                        break
            if ok:
                rw[2 * x] = rw.get(2 * x, 0) + 1
                for y in S:
                    rw[x + y] = rw.get(x + y, 0) + 1
                S.append(x)
        S_set = set(S)
        rem = [x for x in W if x not in S_set]
        for _ in range(ls_steps):
            if not S or not rem:
                break
            idx = rng.randrange(len(S))
            rx = S.pop(idx)
            S_set.remove(rx)
            rw[2 * rx] -= 1
            for y in S:
                rw[rx + y] -= 1
            added = []
            rng.shuffle(rem)
            for cand in rem[:min(len(rem), 60)]:
                ok = rw.get(2 * cand, 0) < cap
                if ok:
                    for y in S:
                        if rw.get(cand + y, 0) >= cap:
                            ok = False
                            break
                if ok:
                    rw[2 * cand] = rw.get(2 * cand, 0) + 1
                    for y in S:
                        rw[cand + y] = rw.get(cand + y, 0) + 1
                    S.append(cand)
                    S_set.add(cand)
                    added.append(cand)
                    if len(added) >= 2:
                        break
            if not added:
                rw[2 * rx] = rw.get(2 * rx, 0) + 1
                for y in S:
                    rw[rx + y] = rw.get(rx + y, 0) + 1
                S.append(rx)
                S_set.add(rx)
            else:
                rem = [x for x in W if x not in S_set]
        if len(S) > len(best):
            best = S
    return best

def main():
    t0 = time.time()
    rng = random.Random(20270101)
    qs = [2, 3, 4, 5, 7, 8, 9, 11]

    print("=== CREMONA-PGL(3, q) INTEGER ESCAPE AUDIT (A_1 = 2v*B_0 + B_0 in Z) ===")
    print(f"{'q':>2} {'v':>3} | {'cross_r':>7} {'min_intR':>8} | {'Sid_Z':>5} {'/q√ln':>6} {'/v^.67':>6} {'/v':>5} | {'B22_Z':>5} {'/v^.8':>6} {'/v':>5}")
    print("-" * 82)

    for q in qs:
        v, D, pts, pt_to_idx, add, mul, inv = build_singer_pg(q)
        n_mats = 40 if q <= 5 else (20 if q <= 8 else 12)
        best_min_intR = 10**9
        best_sid_W = None
        best_b22_W = None
        best_sid_sz = 0
        best_b22_sz = 0
        verified_cross = 0

        # Screen n_mats random PGL(3, q) collineations
        cand_Ws = []
        for i in range(n_mats):
            M = random_gl3(q, add, mul, rng)
            W = cremona_perm_Z(v, pts, pt_to_idx, add, mul, inv, M)
            if i < 3:
                cr = check_cross_b22_Z(v, D, W)
                assert cr <= 2, f"Cross violation at q={q}: {cr}"
                verified_cross = max(verified_cross, cr)
            mr, gt1, gt2 = internal_stats_Z(W)
            if mr < best_min_intR:
                best_min_intR = mr
            cand_Ws.append((gt1, gt2, mr, W))

        # Pick top few lowest-collision collineations for Sidon & B22 subset extraction
        cand_Ws.sort(key=lambda t: (t[0], t[2]))
        top_k = min(5, len(cand_Ws))
        restarts = 10 if q <= 7 else 5
        ls = 180 if q <= 7 else 80
        for _, _, _, W in cand_Ws[:top_k]:
            S = max_b2g_subset_Z(W, 1, rng, restarts=restarts, ls_steps=ls)
            if len(S) > best_sid_sz:
                best_sid_sz = len(S)
                best_sid_W = S

        cand_Ws.sort(key=lambda t: (t[1], t[2]))
        for _, _, _, W in cand_Ws[:top_k]:
            S = max_b2g_subset_Z(W, 2, rng, restarts=restarts, ls_steps=ls)
            if len(S) > best_b22_sz:
                best_b22_sz = len(S)
                best_b22_W = S

        # Strictly verify best Sidon & B22 subsets in Z (both internal AND cross!)
        mr_s, gt1_s, _ = internal_stats_Z(best_sid_W)
        assert mr_s <= 1 and gt1_s == 0
        assert check_cross_b22_Z(v, D, best_sid_W) <= 2
        mr_b, _, gt2_b = internal_stats_Z(best_b22_W)
        assert mr_b <= 2 and gt2_b == 0
        assert check_cross_b22_Z(v, D, best_b22_W) <= 2

        qln = q * math.sqrt(math.log(v))
        v23 = v ** (2.0 / 3.0)
        v45 = v ** (4.0 / 5.0)
        print(
            f"{q:2d} {v:3d} | "
            f"{verified_cross:7d} {best_min_intR:8d} | "
            f"{best_sid_sz:5d} {best_sid_sz/qln:6.2f} {best_sid_sz/v23:6.2f} {best_sid_sz/v:5.2f} | "
            f"{best_b22_sz:5d} {best_b22_sz/v45:6.2f} {best_b22_sz/v:5.2f}"
        )

    print(f"\nDone in {time.time() - t0:.2f}s.")

if __name__ == "__main__":
    main()
