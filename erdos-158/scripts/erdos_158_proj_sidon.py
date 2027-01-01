#!/usr/bin/env python3
"""
Projective / Cyclic-Group 1-Per-Slice, Sidon, and B_2[2] Extension Audit
on G = (Z/M_B Z) x (Z/v Z) with Singer difference sets B_0, H_0.

Tests:
  0. Exact verification of the full-density Anti-Diagonal escape W = {(x, -x)} (|W| = v).
  1. Unconstrained 1-per-slice (symmetric p0 = q0): greedy + 1-out-k-in local search.
  2. Unconstrained 1-per-slice (asymmetric close prime powers p0 < q0, no isomorphism).
  3. Sidon W + r_{(B0 x H0) + W} <= 2 (Priority 2 in G): greedy, local search, anti-diag seeded.
  4. B_2[2] W + r_{(B0 x H0) + W} <= 2 (exact #158 condition in G): greedy + local search.
  5. Exact branch-and-bound max for q = 2 (v = 7) and q = 3 (v = 13).
"""
import math
import random
import time

# --- Finite field GF(q) arithmetic for q in {2,3,4,5,7,8,9,11} ---

def make_gf(q):
    """Returns (add, mul, zero, one, elems) tables on {0, ..., q-1}."""
    if q in (2, 3, 5, 7, 11):
        add = [[(a + b) % q for b in range(q)] for a in range(q)]
        mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        return add, mul
    if q == 4:
        # F_2[t] / (t^2 + t + 1)
        def m4(a, b):
            r = 0
            for i in range(2):
                if (b >> i) & 1:
                    r ^= (a << i)
            if r & 4:
                r ^= 0b111
            return r
        add = [[a ^ b for b in range(4)] for a in range(4)]
        mul = [[m4(a, b) for b in range(4)] for a in range(4)]
        return add, mul
    if q == 8:
        # F_2[t] / (t^3 + t + 1)
        def m8(a, b):
            r = 0
            for i in range(3):
                if (b >> i) & 1:
                    r ^= (a << i)
            for bit in (4, 3):
                if r & (1 << bit):
                    r ^= (0b1011 << (bit - 3))
            return r
        add = [[a ^ b for b in range(8)] for a in range(8)]
        mul = [[m8(a, b) for b in range(8)] for a in range(8)]
        return add, mul
    if q == 9:
        # F_3[t] / (t^2 + 1); encode a0 + 3*a1
        def a9(a, b):
            return ((a % 3 + b % 3) % 3) + 3 * ((a // 3 + b // 3) % 3)
        def m9(a, b):
            a0, a1 = a % 3, a // 3
            b0, b1 = b % 3, b // 3
            c0 = (a0 * b0 - a1 * b1) % 3
            c1 = (a0 * b1 + a1 * b0) % 3
            return c0 + 3 * c1
        add = [[a9(a, b) for b in range(9)] for a in range(9)]
        mul = [[m9(a, b) for b in range(9)] for a in range(9)]
        return add, mul
    raise ValueError(f"Unsupported q={q}")

def singer_diff_set(q):
    """Construct and assert-verify a Singer planar difference set D_q in Z/vZ (v=q^2+q+1)."""
    v = q * q + q + 1
    add, mul = make_gf(q)
    for c0 in range(1, q):
        for c1 in range(q):
            for c2 in range(q):
                # Companion step: (x0, x1, x2) -> (c0*x2, x0 + c1*x2, x1 + c2*x2)
                x0, x1, x2 = 1, 0, 0
                D = []
                ok = True
                for k in range(v):
                    if k > 0 and x1 == 0 and x2 == 0:
                        ok = False
                        break
                    if x2 == 0:
                        D.append(k)
                    nx0 = mul[c0][x2]
                    nx1 = add[x0][mul[c1][x2]]
                    nx2 = add[x1][mul[c2][x2]]
                    x0, x1, x2 = nx0, nx1, nx2
                if ok and x1 == 0 and x2 == 0 and len(D) == q + 1:
                    diffs = {(a - b) % v for a in D for b in D if a != b}
                    if len(diffs) == v - 1:
                        return v, D
    raise RuntimeError(f"Failed to find Singer set for q={q}")

# --- Fast Group State ---

class GroupEnv:
    def __init__(self, mb, B0, v, H0):
        self.mb = mb
        self.v = v
        self.N = mb * v
        self.B0 = B0
        self.H0 = H0
        self.B_plus = [[(x + b) % mb for b in B0] for x in range(mb)]
        self.H_plus = [[(y + h) % v for h in H0] for y in range(v)]
        self.B_plus_v = [[((x + b) % mb) * v for b in B0] for x in range(mb)]

    def verify_anti_diag(self):
        assert self.mb == self.v and self.B0 == self.H0
        v = self.v
        rc = [0] * self.N
        for x in range(v):
            y = (-x) % v
            hy = self.H_plus[y]
            for g1v in self.B_plus_v[x]:
                for g2 in hy:
                    rc[g1v + g2] += 1
        return max(rc), sum(1 for c in rc if c == 2)

    def can_add_cross(self, rc, x, y):
        hy = self.H_plus[y]
        for g1v in self.B_plus_v[x]:
            for g2 in hy:
                if rc[g1v + g2] >= 2:
                    return False
        return True

    def apply_cross(self, rc, x, y, delta):
        hy = self.H_plus[y]
        for g1v in self.B_plus_v[x]:
            for g2 in hy:
                rc[g1v + g2] += delta

    def can_add_internal(self, rw, W, x, y, cap):
        mb, v = self.mb, self.v
        s0 = ((2 * x) % mb) * v + ((2 * y) % v)
        if rw[s0] >= cap:
            return False
        for wx, wy in W:
            if rw[((x + wx) % mb) * v + ((y + wy) % v)] >= cap:
                return False
        return True

    def apply_internal(self, rw, W, x, y, delta):
        mb, v = self.mb, self.v
        rw[((2 * x) % mb) * v + ((2 * y) % v)] += delta
        for wx, wy in W:
            rw[((x + wx) % mb) * v + ((y + wy) % v)] += delta

    def greedy_run(self, mode, rng, seed_W=None):
        """
        mode:
          '1slice' : unconstrained, at most 1 per vertical slice
          'sidon'  : Sidon W (cap=1), arbitrary slices
          'b22'    : B_2[2] W (cap=2), arbitrary slices
        """
        mb, v = self.mb, self.v
        rc = [0] * self.N
        rw = [0] * self.N if mode in ('sidon', 'b22') else None
        cap = 1 if mode == 'sidon' else (2 if mode == 'b22' else 0)
        used_x = [False] * mb
        W = []
        W_set = set()
        if seed_W:
            for x, y in seed_W:
                assert self.can_add_cross(rc, x, y)
                if rw is not None:
                    assert self.can_add_internal(rw, W, x, y, cap)
                    self.apply_internal(rw, W, x, y, 1)
                self.apply_cross(rc, x, y, 1)
                W.append((x, y))
                W_set.add((x, y))
                used_x[x] = True

        if mode == '1slice':
            xs = [x for x in range(mb) if not used_x[x]]
            rng.shuffle(xs)
            ys = list(range(v))
            for x in xs:
                rng.shuffle(ys)
                for y in ys:
                    if self.can_add_cross(rc, x, y):
                        self.apply_cross(rc, x, y, 1)
                        W.append((x, y))
                        used_x[x] = True
                        break
            return W, rc, rw

        cands = [(x, y) for x in range(mb) for y in range(v) if (x, y) not in W_set]
        rng.shuffle(cands)
        for x, y in cands:
            if self.can_add_cross(rc, x, y) and self.can_add_internal(rw, W, x, y, cap):
                self.apply_internal(rw, W, x, y, 1)
                self.apply_cross(rc, x, y, 1)
                W.append((x, y))
                W_set.add((x, y))
        return W, rc, rw

    def local_improve(self, mode, W, rc, rw, rng, steps=400):
        """1-out, k-in (k >= 1) randomized plateau/ascent search."""
        mb, v = self.mb, self.v
        cap = 1 if mode == 'sidon' else (2 if mode == 'b22' else 0)
        W = list(W)
        W_set = set(W)
        best_W = list(W)
        used_x = [False] * mb
        for x, _ in W:
            used_x[x] = True

        for _ in range(steps):
            if not W:
                break
            idx = rng.randrange(len(W))
            rx, ry = W.pop(idx)
            W_set.remove((rx, ry))
            used_x[rx] = False
            self.apply_cross(rc, rx, ry, -1)
            if rw is not None:
                self.apply_internal(rw, W, rx, ry, -1)

            # Sample candidates to re-fill (up to 2 additions)
            added = []
            tries = min(self.N, 350)
            for _ in range(tries):
                x = rng.randrange(mb)
                if mode == '1slice' and used_x[x]:
                    continue
                y = rng.randrange(v)
                if (x, y) in W_set:
                    continue
                if self.can_add_cross(rc, x, y):
                    if rw is None or self.can_add_internal(rw, W, x, y, cap):
                        if rw is not None:
                            self.apply_internal(rw, W, x, y, 1)
                        self.apply_cross(rc, x, y, 1)
                        W.append((x, y))
                        W_set.add((x, y))
                        used_x[x] = True
                        added.append((x, y))
                        if len(added) >= 2:
                            break
            if len(added) == 0:
                # Revert deletion
                if rw is not None:
                    self.apply_internal(rw, W, rx, ry, 1)
                self.apply_cross(rc, rx, ry, 1)
                W.append((rx, ry))
                W_set.add((rx, ry))
                used_x[rx] = True
            elif len(W) > len(best_W):
                best_W = list(W)
        return best_W

    def stats(self, W):
        vx = {}
        hy = {}
        ad = {}
        for x, y in W:
            vx[x] = vx.get(x, 0) + 1
            hy[y] = hy.get(y, 0) + 1
            if self.mb == self.v:
                s = (x + y) % self.v
                ad[s] = ad.get(s, 0) + 1
        max_v = max(vx.values()) if vx else 0
        max_h = max(hy.values()) if hy else 0
        max_ad = max(ad.values()) if ad else 0
        return max_v, max_h, max_ad

def exact_max_fixed_origin(env, cap, node_limit=400000):
    """Exact branch-and-bound for max |W| containing (0,0) with r_cross<=2 and r_W<=cap."""
    mb, v = env.mb, env.v
    rc = [0] * env.N
    rw = [0] * env.N
    W = [(0, 0)]
    env.apply_cross(rc, 0, 0, 1)
    env.apply_internal(rw, [], 0, 0, 1)
    cands = [(x, y) for x in range(mb) for y in range(v) if (x, y) != (0, 0)]
    best = [1]
    nodes = [0]
    aborted = [False]

    def dfs(avail):
        nodes[0] += 1
        if nodes[0] > node_limit:
            aborted[0] = True
            return
        if len(W) > best[0]:
            best[0] = len(W)
        if len(W) + len(avail) <= best[0]:
            return
        for i, (x, y) in enumerate(avail):
            if len(W) + (len(avail) - i) <= best[0]:
                break
            env.apply_internal(rw, W, x, y, 1)
            env.apply_cross(rc, x, y, 1)
            W.append((x, y))
            nxt = [
                (nx, ny) for nx, ny in avail[i + 1:]
                if env.can_add_cross(rc, nx, ny) and env.can_add_internal(rw, W, nx, ny, cap)
            ]
            dfs(nxt)
            W.pop()
            env.apply_cross(rc, x, y, -1)
            env.apply_internal(rw, W, x, y, -1)
            if aborted[0]:
                return

    init_avail = [
        (x, y) for x, y in cands
        if env.can_add_cross(rc, x, y) and env.can_add_internal(rw, W, x, y, cap)
    ]
    dfs(init_avail)
    return best[0], nodes[0], aborted[0]

def main():
    t0 = time.time()
    rng = random.Random(20261231)
    qs = [2, 3, 4, 5, 7, 8, 9, 11]
    singers = {q: singer_diff_set(q) for q in qs}

    print("=== 0. ANTI-DIAGONAL ESCAPE VERIFICATION (W = {(x, -x)}, |W| = v = sqrt(|G|)) ===")
    for q in qs:
        v, D = singers[q]
        env = GroupEnv(v, D, v, D)
        max_r, sat_cnt = env.verify_anti_diag()
        print(f"  q={q:2d}, v={v:3d}, |G|={v*v:5d}: |W_anti|={v:3d}, max_r={max_r}, |S_2|={sat_cnt:5d} ({sat_cnt/(v*v):.3f}|G|)")

    print("\n=== 1. SYMMETRIC G = (Z/vZ)^2: 1-PER-SLICE vs SIDON vs B_2[2] ===")
    print(f"{'q':>2} {'v':>3} | {'1sl_max':>7} {'/v':>5} {'/(q√ln)':>7} | {'Sid_max':>7} {'/q':>5} {'/(q√ln)':>7} {'mV,mH,ad':>8} | {'B22_max':>7} {'/q':>5} {'/(q√ln)':>7} {'mV,mH,ad':>8}")
    print("-" * 98)
    for q in qs:
        v, D = singers[q]
        env = GroupEnv(v, D, v, D)
        trials = 25 if q <= 7 else (12 if q <= 9 else 6)
        ls_steps = 450 if q <= 7 else (250 if q <= 9 else 120)
        qln = q * math.sqrt(math.log(v))

        # 1-per-slice (unconstrained, random greedy + local search)
        best_1s = []
        for _ in range(trials):
            W, rc, rw = env.greedy_run('1slice', rng)
            W = env.local_improve('1slice', W, rc, rw, rng, steps=ls_steps)
            if len(W) > len(best_1s):
                best_1s = W

        # Sidon (both fresh and anti-diag seeded {(x, -x) : x in D})
        best_sid = []
        seed_sid = [(x, (-x) % v) for x in D]
        for t in range(trials):
            W, rc, rw = env.greedy_run('sidon', rng, seed_W=(seed_sid if t < 3 else None))
            W = env.local_improve('sidon', W, rc, rw, rng, steps=ls_steps)
            if len(W) > len(best_sid):
                best_sid = W
        sv, sh, sad = env.stats(best_sid)

        # B_2[2]
        best_b22 = []
        for t in range(trials):
            W, rc, rw = env.greedy_run('b22', rng, seed_W=(seed_sid if t < 3 else None))
            W = env.local_improve('b22', W, rc, rw, rng, steps=ls_steps)
            if len(W) > len(best_b22):
                best_b22 = W
        bv, bh, bad = env.stats(best_b22)

        print(
            f"{q:2d} {v:3d} | "
            f"{len(best_1s):7d} {len(best_1s)/v:5.2f} {len(best_1s)/qln:7.2f} | "
            f"{len(best_sid):7d} {len(best_sid)/q:5.2f} {len(best_sid)/qln:7.2f} {sv},{sh},{sad:2d}   | "
            f"{len(best_b22):7d} {len(best_b22)/q:5.2f} {len(best_b22)/qln:7.2f} {bv},{bh},{bad:2d}"
        )

    print("\n=== 2. ASYMMETRIC G = (Z/M_B Z) x (Z/v Z) (p0 < q0, NO ANTI-DIAGONAL) ===")
    pairs = [(2, 3), (3, 4), (4, 5), (5, 7), (7, 8), (8, 9), (9, 11)]
    print(f"{'p0,q0':>6} {'M_B,v':>8} | {'1sl_max':>7} {'/M_B':>5} {'/(G^.25√ln)':>11} | {'Sid_max':>7} {'/(G^.25√ln)':>11} | {'B22_max':>7} {'/(G^.25√ln)':>11}")
    print("-" * 82)
    for p0, q0 in pairs:
        mb, B0 = singers[p0]
        v, H0 = singers[q0]
        env = GroupEnv(mb, B0, v, H0)
        trials = 20 if q0 <= 7 else (10 if q0 <= 9 else 6)
        ls_steps = 350 if q0 <= 7 else (200 if q0 <= 9 else 100)
        scale = ((mb * v) ** 0.25) * math.sqrt(math.log(mb * v) / 2.0)

        best_1s = max(
            (env.local_improve('1slice', *env.greedy_run('1slice', rng), rng, steps=ls_steps) for _ in range(trials)),
            key=len
        )
        best_sid = max(
            (env.local_improve('sidon', *env.greedy_run('sidon', rng), rng, steps=ls_steps) for _ in range(trials)),
            key=len
        )
        best_b22 = max(
            (env.local_improve('b22', *env.greedy_run('b22', rng), rng, steps=ls_steps) for _ in range(trials)),
            key=len
        )
        print(
            f"{p0:2d},{q0:2d}  {mb:3d},{v:3d}  | "
            f"{len(best_1s):7d} {len(best_1s)/mb:5.2f} {len(best_1s)/scale:11.2f} | "
            f"{len(best_sid):7d} {len(best_sid)/scale:11.2f} | "
            f"{len(best_b22):7d} {len(best_b22)/scale:11.2f}"
        )

    print("\n=== 3. EXACT BRANCH-AND-BOUND GROUND TRUTH (q=2, q=3) ===")
    for q in (2, 3):
        v, D = singers[q]
        env = GroupEnv(v, D, v, D)
        for name, cap in (("Sidon", 1), ("B_2[2]", 2)):
            m, nodes, ab = exact_max_fixed_origin(env, cap, node_limit=300000)
            tag = "EXACT" if not ab else "LB(cap)"
            print(f"  q={q} (v={v:2d}) {name:6s}: max |W| = {m:2d}  [{tag}, nodes={nodes}]")

    print(f"\nDone in {time.time() - t0:.2f}s.")

if __name__ == "__main__":
    main()
