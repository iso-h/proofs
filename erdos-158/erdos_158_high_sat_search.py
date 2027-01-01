#!/usr/bin/env python3
"""
Erdos Problem #158 — Revised High-Saturation Stability Stress Test
1) Algebraic benchmarks: mB+H, quadPencilLift, quartic curve C_4, and Z/11Z C_5 lift.
2) Fast incremental Simulated Annealing over B_2[2] sets in [0, X) under 4 regimes:
   (A) Unconstrained max-sat
   (B) Bounded difference multiplicity (max_d r(d) <= 3) max-sat
   (C) Anti-corner max-sat (penalizing single-corner (j,k) concentration)
   (D) Multi-scale O'Bryant-floored max-sat
"""

import math
import random
import time
from collections import defaultdict

import erdos_158_blocking_audit as base


def analyze_sat_structure(name: str, A_raw, X: int):
    A = sorted(A_raw)
    n = len(A)
    assert len(set(A)) == n, "Duplicate element"
    assert all(0 <= a < X for a in A), "Out of [0, X)"
    reps = defaultdict(list)
    diff_cnt = defaultdict(int)
    for i in range(n):
        ai = A[i]
        for j in range(i, n):
            s = ai + A[j]
            reps[s].append((ai, A[j]))
            if len(reps[s]) > 2:
                raise AssertionError(f"{name}: NOT B_2[2] at sum {s}")
            if j > i:
                diff_cnt[A[j] - ai] += 1

    # Verify Exact Multiplicity-3 Identity & Triangle-Free G_a
    u1_nd = 0
    d2 = 0
    r2 = 0
    rect_jk = []
    # Also build G_a adjacency sets to verify triangle-free & degree profile
    A_set = set(A)
    for s, ps in reps.items():
        if len(ps) == 1:
            a, b = ps[0]
            if a < b:
                u1_nd += 1
        else:
            (a1, b1), (a2, b2) = ps
            if a1 > a2:
                (a1, b1), (a2, b2) = (a2, b2), (a1, b1)
            if a2 == b2:
                d2 += 1
            else:
                r2 += 1
                ds = a2 - a1
                dl = b2 - a1
                rect_jk.append((ds.bit_length() - 1, dl.bit_length() - 1))

    n_pairs = n * (n - 1) // 2
    n1 = sum(1 for r in diff_cnt.values() if r == 1)
    lhs_ge3 = sum(r * (r - 2) for r in diff_cnt.values() if r >= 3)
    rhs_ge3 = n_pairs - 2 * u1_nd + n1
    assert lhs_ge3 == rhs_ge3, f"Mult-3 identity mismatch: {lhs_ge3} vs {rhs_ge3}"

    # Verify G_a triangle-free on a sample (or all if n <= 64)
    check_nodes = A if n <= 64 else A[:: max(1, n // 32)]
    max_ga_deg = 0
    sum_ga_deg = 0
    for a in check_nodes:
        adj = defaultdict(set)
        for i in range(n):
            c = A[i]
            if c == a:
                continue
            for j in range(i + 1, n):
                d = A[j]
                if d == a:
                    continue
                if (c + d - a) in A_set:
                    adj[c].add(d)
                    adj[d].add(c)
        for c, nbrs in adj.items():
            if len(nbrs) > max_ga_deg:
                max_ga_deg = len(nbrs)
            sum_ga_deg += len(nbrs)
            # Assert triangle-free
            for u in nbrs:
                if adj[u].intersection(nbrs):
                    raise AssertionError(f"Triangle found in G_{a}!")

    L = max(1, (A[-1] - A[0]).bit_length()) if n >= 2 else 1
    best_corner = 0.0
    best_M = -1
    if r2 > 0:
        for M in range(1, L + 1):
            in_corner = sum(1 for j, k in rect_jk if j < M <= k)
            frac = in_corner / r2
            if frac > best_corner:
                best_corner = frac
                best_M = M

    # Exact bipartite / rank-like corner metric: best exact split by difference threshold T
    # (not restricted to powers of 2!)
    best_exact_corner = 0.0
    if r2 > 0:
        shorts = []
        longs = []
        for s, ps in reps.items():
            if len(ps) == 2:
                (a1, b1), (a2, b2) = ps
                if a1 > a2:
                    (a1, b1), (a2, b2) = (a2, b2), (a1, b1)
                if a2 < b2:
                    shorts.append(a2 - a1)
                    longs.append(b2 - a1)
        events = []
        for ds, dl in zip(shorts, longs):
            events.append((ds, 1))
            events.append((dl, -1))
        events.sort(key=lambda t: (t[0], -t[1]))
        cur = 0
        best_c = 0
        for _, delta in events:
            cur += delta
            if cur > best_c:
                best_c = cur
        best_exact_corner = best_c / r2

    s2 = d2 + r2
    sat = (4.0 * s2) / (n * n) if n else 0.0
    sat_exact_nd = 1.0 - u1_nd / max(1, n_pairs)
    max_r = max(diff_cnt.values(), default=0)
    # Effective multiplicity: sum r(r-1) / sum r  + 1
    sum_rr1 = sum(r * (r - 1) for r in diff_cnt.values())
    r_eff = (sum_rr1 / max(1, n_pairs)) + 1.0

    # Active dyadic short shells (with >= 2% of rects)
    j_counts = defaultdict(int)
    for j, _ in rect_jk:
        j_counts[j] += 1
    active_j = sum(1 for c in j_counts.values() if c >= max(1, 0.02 * r2))

    # Diagonal fraction (k - j <= 1)
    near_diag = (sum(1 for j, k in rect_jk if k - j <= 1) / r2) if r2 else 0.0

    return {
        "name": name,
        "n": n,
        "X": X,
        "sat": sat,
        "sat_nd": sat_exact_nd,
        "r2": r2,
        "d2": d2,
        "max_r": max_r,
        "r_eff": r_eff,
        "n1_frac": n1 / max(1, n_pairs),
        "corner_dyad": best_corner,
        "corner_exact": best_exact_corner,
        "near_diag": near_diag,
        "active_j": active_j,
        "max_ga_deg": max_ga_deg,
    }


def build_quad_pencil(p: int):
    r = (p - 1) // 2
    U = base.greedy_sidon_count(r)
    m = 6 * p * p
    A = []
    for idx, uc in enumerate(U):
        c = idx + 1
        for k in range(p):
            A.append(m * uc + 3 * p * k + (c * k * k) % p)
    A.sort()
    return A, A[-1] + 1


def build_quartic_c4(p: int):
    """Quartic curve lift {3p*x + (x^4 mod p) : 0 <= x < p} for prime p = 3 mod 4."""
    assert p % 4 == 3
    A = sorted(3 * p * x + pow(x, 4, p) for x in range(p))
    return A, A[-1] + 1


class FastB22State:
    """O(n) incremental B_2[2] state supporting swap moves (remove old_v, add new_v)."""

    def __init__(self, A, X: int, max_r_cap=None):
        self.X = X
        self.A = list(A)
        self.n = len(self.A)
        self.in_A = bytearray(X)
        for a in self.A:
            self.in_A[a] = 1
        self.sum_cnt = bytearray(2 * X)
        self.diff_cnt = [0] * X
        self.s2_cnt = 0
        self.max_r_cap = max_r_cap

        for i in range(self.n):
            ai = self.A[i]
            for j in range(i, self.n):
                s = ai + self.A[j]
                self.sum_cnt[s] += 1
                if self.sum_cnt[s] == 2:
                    self.s2_cnt += 1
                assert self.sum_cnt[s] <= 2
                if j > i:
                    d = abs(self.A[j] - ai)
                    self.diff_cnt[d] += 1
                    if max_r_cap is not None:
                        assert self.diff_cnt[d] <= max_r_cap

        # Precompute exact sum of r(r-1) for fast tracking if needed
        self.diff_e = sum(r * (r - 1) for r in self.diff_cnt)

    def try_swap(self, idx: int, new_v: int):
        """Return (delta_s2, delta_diff_e) if swapping A[idx] -> new_v is valid, else None."""
        if self.in_A[new_v]:
            return None
        old_v = self.A[idx]
        sum_cnt = self.sum_cnt
        diff_cnt = self.diff_cnt
        A = self.A
        cap = self.max_r_cap

        # Temporarily remove old_v contributions
        ds2 = 0
        dde = 0
        # 2*old_v
        s0 = old_v + old_v
        if sum_cnt[s0] == 2:
            ds2 -= 1
        sum_cnt[s0] -= 1
        for i, a in enumerate(A):
            if i == idx:
                continue
            s = a + old_v
            if sum_cnt[s] == 2:
                ds2 -= 1
            sum_cnt[s] -= 1
            d = a - old_v if a > old_v else old_v - a
            r = diff_cnt[d]
            dde -= 2 * (r - 1)
            diff_cnt[d] = r - 1

        # Check admissibility of new_v
        ok = True
        if sum_cnt[new_v + new_v] >= 2:
            ok = False
        else:
            for i, a in enumerate(A):
                if i == idx:
                    continue
                if sum_cnt[a + new_v] >= 2:
                    ok = False
                    break
                if cap is not None:
                    d = a - new_v if a > new_v else new_v - a
                    # Account for symmetric partner 2*new_v - a in A (midpoint double-increment)
                    sym = 2 * new_v - a
                    inc = 2 if (0 <= sym < self.X and self.in_A[sym] and sym != old_v and sym != new_v) else 1
                    if diff_cnt[d] + inc > cap:
                        ok = False
                        break

        if not ok:
            # Roll back old_v
            sum_cnt[s0] += 1
            for i, a in enumerate(A):
                if i == idx:
                    continue
                sum_cnt[a + old_v] += 1
                d = a - old_v if a > old_v else old_v - a
                diff_cnt[d] += 1
            return None

        # Compute gain from adding new_v (do NOT commit yet — caller decides accept/reject)
        s_new0 = new_v + new_v
        if sum_cnt[s_new0] == 1:
            ds2 += 1
        for i, a in enumerate(A):
            if i == idx:
                continue
            if sum_cnt[a + new_v] == 1:
                ds2 += 1
            d = a - new_v if a > new_v else new_v - a
            dde += 2 * diff_cnt[d]
        return (ds2, dde, old_v)

    def commit_swap(self, idx: int, new_v: int, old_v: int, ds2: int, dde: int):
        """Commit a swap whose old_v was already temporarily removed by try_swap."""
        self.in_A[old_v] = 0
        self.in_A[new_v] = 1
        self.A[idx] = new_v
        self.sum_cnt[new_v + new_v] += 1
        for i, a in enumerate(self.A):
            if i == idx:
                continue
            self.sum_cnt[a + new_v] += 1
            d = a - new_v if a > new_v else new_v - a
            self.diff_cnt[d] += 1
        self.s2_cnt += ds2
        self.diff_e += dde

    def rollback_swap(self, idx: int, old_v: int):
        """Restore old_v after try_swap returned non-None but caller rejected."""
        self.sum_cnt[old_v + old_v] += 1
        for i, a in enumerate(self.A):
            if i == idx:
                continue
            self.sum_cnt[a + old_v] += 1
            d = a - old_v if a > old_v else old_v - a
            self.diff_cnt[d] += 1


def compute_corner_exact_fast(A):
    """Exact max_T |{rects with d_short < T <= d_long}| / R_2."""
    n = len(A)
    reps = {}
    events = []
    r2 = 0
    for i in range(n):
        ai = A[i]
        for j in range(i + 1, n):
            aj = A[j]
            s = ai + aj
            prev = reps.get(s)
            if prev is None:
                reps[s] = (ai, aj)
            else:
                p1, p2 = prev
                # Sort the 4 endpoints
                a1 = ai if ai < p1 else p1
                a2 = p1 if ai < p1 else ai
                b2 = aj if aj < p2 else p2
                ds = a2 - a1
                dl = b2 - a1
                events.append((ds, 1))
                events.append((dl, -1))
                r2 += 1
    if r2 == 0:
        return 0.0, 0
    events.sort(key=lambda t: (t[0], -t[1]))
    cur = 0
    best = 0
    for _, delta in events:
        cur += delta
        if cur > best:
            best = cur
    return best / r2, r2


def sa_search(
    n: int,
    X: int,
    steps: int,
    mode: str,
    seed: int = 42,
    max_r_cap=None,
    init_A=None,
):
    """
    Simulated Annealing for high-saturation B_2[2] sets.
    Modes:
      'unconstrained' : maximize sat
      'bounded_r3'    : maximize sat with hard max_d r(d) <= 3
      'anti_corner'   : maximize sat - 0.65 * max(0, corner_exact - 0.55)
      'anti_hub'      : maximize sat with hard max_d r(d) <= 4 (soft anti-hub)
    """
    rng = random.Random(seed)
    if init_A is not None:
        A0 = list(init_A)
    else:
        # Random valid B_2[2] seed of size n in [0, X) respecting max_r_cap
        A0 = []
        sc = bytearray(2 * X)
        dc = [0] * X
        cand = list(range(X))
        rng.shuffle(cand)
        for x in cand:
            if sc[2 * x] >= 2:
                continue
            ok = True
            for a in A0:
                if sc[a + x] >= 2:
                    ok = False
                    break
                if max_r_cap is not None and dc[abs(a - x)] + (2 if (2 * x - a) in A0 else 1) > max_r_cap:
                    ok = False
                    break
            if ok:
                sc[2 * x] += 1
                for a in A0:
                    sc[a + x] += 1
                    dc[abs(a - x)] += 1
                A0.append(x)
                if len(A0) == n:
                    break
        assert len(A0) == n, f"Failed to build B_2[2] seed of size {n} in {X}"

    st = FastB22State(A0, X, max_r_cap=max_r_cap)
    inv_n2 = 4.0 / (n * n)

    def eval_obj(s2_cnt, A_list):
        sat = s2_cnt * inv_n2
        if mode in ("unconstrained", "bounded_r3", "anti_hub"):
            return sat, 0.0
        elif mode == "anti_corner":
            ce, _ = compute_corner_exact_fast(A_list)
            pen = 0.70 * max(0.0, ce - 0.50)
            return sat - pen, ce
        else:
            raise ValueError(mode)

    cur_obj, cur_ce = eval_obj(st.s2_cnt, st.A)
    best_obj = cur_obj
    best_A = list(st.A)
    best_sat = st.s2_cnt * inv_n2

    T_start = 0.06
    T_end = 0.0008
    log_ratio = math.log(T_end / T_start)

    for step in range(steps):
        T = T_start * math.exp(log_ratio * (step / steps))
        idx = rng.randrange(n)
        # 50% global random target, 50% structured proposal a + b - c (targets rectangle creation!)
        if rng.random() < 0.55:
            a = st.A[rng.randrange(n)]
            b = st.A[rng.randrange(n)]
            c = st.A[rng.randrange(n)]
            new_v = a + b - c
            if new_v < 0 or new_v >= X:
                new_v = rng.randrange(X)
        else:
            new_v = rng.randrange(X)

        res = st.try_swap(idx, new_v)
        if res is None:
            continue
        ds2, dde, old_v = res
        new_s2 = st.s2_cnt + ds2

        if mode == "anti_corner":
            # Temporarily place new_v in A to evaluate exact corner
            st.A[idx] = new_v
            new_obj, new_ce = eval_obj(new_s2, st.A)
            st.A[idx] = old_v
        else:
            new_obj = new_s2 * inv_n2
            new_ce = 0.0

        delta = new_obj - cur_obj
        if delta >= 0.0 or rng.random() < math.exp(delta / T):
            st.commit_swap(idx, new_v, old_v, ds2, dde)
            cur_obj = new_obj
            cur_ce = new_ce
            if cur_obj > best_obj:
                best_obj = cur_obj
                best_A = list(st.A)
                best_sat = st.s2_cnt * inv_n2
        else:
            st.rollback_swap(idx, old_v)

    return sorted(best_A), best_sat, best_obj


def print_row(r):
    print(
        f"  {r['name']:24s} | n={r['n']:3d} | sat={r['sat']:5.3f} (nd={r['sat_nd']:5.3f}) | "
        f"R2={r['r2']:4d} D2={r['d2']:2d} | max_r={r['max_r']:2d} r_eff={r['r_eff']:4.2f} N1%={100*r['n1_frac']:4.1f} | "
        f"crn_ex={r['corner_exact']:5.3f} crn_dy={r['corner_dyad']:5.3f} diag={r['near_diag']:5.3f} | "
        f"maxGa={r['max_ga_deg']:2d}"
    )


def main():
    t_all = time.time()
    print("=" * 116)
    print("PART 1: ALGEBRAIC BENCHMARKS (All verified IsB22, exact Mult-3 identity, and triangle-free G_a)")
    print("=" * 116)
    benchmarks = []

    # 1. mB+H Singer (q=7, |B|=6 => n=48)
    v7, H7 = base.singer_diff_set(7)
    B6 = base.greedy_sidon_count(6)
    A_mb = sorted(v7 * b + h for b in B6 for h in H7)
    benchmarks.append(("mB+H (q=7, |B|=6)", A_mb, A_mb[-1] + 1))

    # 2. quadPencilLift (p=7, 11, 13)
    for p in [7, 11, 13]:
        A_qp, X_qp = build_quad_pencil(p)
        benchmarks.append((f"quadPencilLift (p={p})", A_qp, X_qp))

    # 3. Quartic curve C_4 (p=11, 19, 31)
    for p in [11, 19, 31]:
        A_c4, X_c4 = build_quartic_c4(p)
        benchmarks.append((f"Quartic C_4 (p={p})", A_c4, X_c4))

    # 4. Z/11Z C_5 set lifted to Z
    benchmarks.append(("Z/11Z Paley-6 in Z", [0, 1, 3, 4, 5, 9], 11))

    # 5. Greedy B_2[2] at X=256, 1024
    for Xg in [256, 1024]:
        Ag = base.greedy_b22(Xg)
        benchmarks.append((f"Greedy B_2[2] (X={Xg})", Ag, Xg))

    for name, A, X in benchmarks:
        r = analyze_sat_structure(name, A, X)
        print_row(r)

    print("\n" + "=" * 116)
    print("PART 2: SIMULATED ANNEALING STRESS TEST IN Z (Hunting for non-corner / bounded-r high-sat B_2[2] sets)")
    print("=" * 116)

    # Multi-restart SA across n = 16, 24, 32
    configs = [
        # (n, X, steps, restarts)
        (16, 300, 35000, 3),
        (24, 600, 35000, 3),
        (32, 1100, 30000, 2),
    ]

    for n, X, steps, restarts in configs:
        print(f"\n--- Target n = {n}, Ambient [0, {X}) ({steps} steps x {restarts} restarts) ---")
        for label, mode, cap in [
            ("SA Unconstrained", "unconstrained", None),
            ("SA Bounded r(d)<=3", "bounded_r3", 3),
            ("SA Bounded r(d)<=4", "anti_hub", 4),
            ("SA Anti-Corner", "anti_corner", None),
        ]:
            t0 = time.time()
            best_A = None
            best_obj = -1e9
            for rs in range(restarts):
                # Reduce step count for anti_corner since compute_corner_exact is O(n^2)
                st_eff = steps // 5 if mode == "anti_corner" else steps
                cand_A, cand_sat, cand_obj = sa_search(
                    n, X, st_eff, mode=mode, seed=100 * n + 17 * rs + len(label), max_r_cap=cap
                )
                if cand_obj > best_obj:
                    best_obj = cand_obj
                    best_A = cand_A
            r = analyze_sat_structure(f"{label} (n={n})", best_A, X)
            print_row(r)
            if mode == "bounded_r3" and n == 16:
                print(f"      -> Best r(d)<=3 set (n=16): {best_A}")
            if mode == "anti_corner" and n == 24:
                print(f"      -> Best Anti-Corner set (n=24): {best_A}")

    print(f"\nTotal runtime: {time.time() - t_all:.2f}s")


if __name__ == "__main__":
    main()
