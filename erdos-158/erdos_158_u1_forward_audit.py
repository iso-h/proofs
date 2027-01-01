#!/usr/bin/env python3
"""
Erdos Problem #158 — Forward Blocking (M1 / M2a / M2b / M3), U_1-Conflict Graph G_{U_1},
and Adversarial Multi-Scale Audit (Comp-Spec Epoch & U1-Min Greedy).
"""

import math
import time
from array import array
from bisect import bisect_right
from collections import defaultdict

import erdos_158_blocking_audit as base


def verify_b22(A, X: int):
    A = sorted(A)
    assert len(A) == len(set(A)), "Duplicate elements"
    assert all(0 <= a < X for a in A), "Out of range"
    cnt = defaultdict(int)
    n = len(A)
    for i in range(n):
        ai = A[i]
        for j in range(i, n):
            s = ai + A[j]
            cnt[s] += 1
            if cnt[s] > 2:
                raise AssertionError(f"NOT B_2[2] at sum {s}")
    return A


def build_gapped_4vb_plus_h(X: int):
    """Best odd-prime gapped Singer product 4vB + H subset [0, X) (leaves [2v, 3v) mod 4v M1/M2a-open)."""
    best = None
    best_meta = None
    for q in [7, 11, 13, 17, 19, 23, 29, 31]:
        v, H = base.singer_diff_set(q)
        m = 4 * v
        if H[-1] >= X:
            continue
        b_lim = (X - 1 - H[-1]) // m + 1
        B = base.greedy_sidon(b_lim)
        A = sorted(m * b + h for b in B for h in H)
        if best is None or len(A) > len(best):
            best = A
            best_meta = (q, v, m, len(B), len(H))
    q, v, m, nB, nH = best_meta
    return best, f"q={q}, 4v={m}, |B|={nB}, |H|={nH}"


def build_comp_spec_epoch(X: int):
    """
    Adversarial #1 (Escape Hatch #2): Complementary-Spectrum Dyadic Epochs.
    Seed on [0, 64) via greedy B_2[2]; on each dyadic epoch [2^k, 2^{k+1}), greedily pick E_k
    subject to IsB22 AND D(E_k) disjoint from D(A_{<2^k}) (forcing M2a=0, M2b=0 against prefix).
    """
    seed_lim = min(64, X)
    A = base.greedy_b22(seed_lim)
    sum_cnt = bytearray(2 * X)
    blocked = bytearray(X)
    prefix_diffs = bytearray(X)

    n0 = len(A)
    for i in range(n0):
        ai = A[i]
        for j in range(i, n0):
            s = ai + A[j]
            sum_cnt[s] += 1
            if sum_cnt[s] == 2:
                for b in A:
                    t = s - b
                    if seed_lim <= t < X:
                        blocked[t] = 1
        for j in range(i + 1, n0):
            prefix_diffs[A[j] - ai] = 1

    L = seed_lim
    ep_sizes = []
    while L < X:
        R = min(2 * L, X)
        E = []
        for x in range(L, R):
            if blocked[x]:
                continue
            ok = True
            for y in E:
                if prefix_diffs[x - y]:
                    ok = False
                    break
            if not ok:
                continue
            E.append(x)
            A.append(x)
            for a in A:
                s = a + x
                c = sum_cnt[s] + 1
                sum_cnt[s] = c
                if c == 2:
                    for b in A:
                        t = s - b
                        if x < t < X:
                            blocked[t] = 1
        for y in E:
            for a in A:
                if a < y:
                    prefix_diffs[y - a] = 1
        ep_sizes.append(len(E))
        L = R
    return sorted(A), f"dyadic epochs={ep_sizes}"


def build_u1_min_greedy(X: int):
    """
    Adversarial #2 (Escape Hatch #1): U_1-Minimizing / High-Saturation Dyadic Greedy.
    On each dyadic block [2^k, 2^{k+1}), repeatedly pick the admissible x maximizing
    h_1(x) = |{a in A : a + x in U_1(A)}| (equivalently minimizing Delta |U_1|).
    """
    seed_lim = min(16, X)
    A = base.greedy_b22(seed_lim)
    sum_cnt = bytearray(2 * X)
    U1_set = set()
    S2_set = set()

    n0 = len(A)
    for i in range(n0):
        ai = A[i]
        for j in range(i, n0):
            s = ai + A[j]
            sum_cnt[s] += 1
            if sum_cnt[s] == 1:
                U1_set.add(s)
            elif sum_cnt[s] == 2:
                U1_set.discard(s)
                S2_set.add(s)

    L = seed_lim
    while L < X:
        R = min(2 * L, X)
        W = R - L
        blocked = bytearray(W)
        h1 = array("i", [0]) * W

        for s in S2_set:
            if (s & 1) == 0:
                half = s >> 1
                if L <= half < R:
                    blocked[half - L] = 1
            if s >= L:
                for a in A:
                    t = s - a
                    if L <= t < R:
                        blocked[t - L] = 1

        for s in U1_set:
            if s >= L:
                for a in A:
                    t = s - a
                    if L <= t < R:
                        h1[t - L] += 1

        U1_hi = []
        S2_hi = []

        while True:
            best_off = -1
            best_sc = -1
            for off in range(W):
                if blocked[off] == 0:
                    sc = h1[off]
                    if sum_cnt[2 * (L + off)] == 1:
                        sc += 1
                    if sc > best_sc:
                        best_sc = sc
                        best_off = off
            if best_off < 0:
                break

            x = L + best_off
            blocked[best_off] = 1

            for s in U1_hi:
                if sum_cnt[s] == 1:
                    t = s - x
                    if L <= t < R:
                        h1[t - L] += 1
            for s in S2_hi:
                t = s - x
                if L <= t < R:
                    blocked[t - L] = 1

            A.append(x)
            for a in A:
                s = a + x
                c = sum_cnt[s] + 1
                sum_cnt[s] = c
                if c == 1:
                    U1_set.add(s)
                    if s >= 2 * L:
                        U1_hi.append(s)
                    for b in A:
                        t = s - b
                        if L <= t < R:
                            h1[t - L] += 1
                elif c == 2:
                    U1_set.discard(s)
                    S2_set.add(s)
                    if s >= 2 * L:
                        S2_hi.append(s)
                    if (s & 1) == 0:
                        half = s >> 1
                        if L <= half < R:
                            blocked[half - L] = 1
                    for b in A:
                        t = s - b
                        if L <= t < R:
                            blocked[t - L] = 1
                            h1[t - L] -= 1
                else:
                    raise AssertionError(f"U1-Min Greedy violated B2[2] at s={s}")
        L = R

    return sorted(A), "dyadic max-h1(x) lookahead"


def epair_profile(A, Ns):
    """Exact E_pair(N)/N = (2/N^2) * sum_{d=1}^{N-1} (N - d) r_{A-A}(d)."""
    maxN = max(Ns)
    diff_cnt = defaultdict(int)
    n = len(A)
    for i in range(n):
        ai = A[i]
        for j in range(i + 1, n):
            d = A[j] - ai
            if d < maxN:
                diff_cnt[d] += 1
    out = {}
    for N in Ns:
        num = 0
        for d, r in diff_cnt.items():
            if d < N:
                num += (N - d) * r
        out[N] = (2.0 * num) / (N * N)
    return out


def analyze_forward(name: str, A_raw, meta: str, X: int):
    t0 = time.time()
    A = verify_b22(A_raw, X)
    W_lo = X // 2
    W_hi = X
    W_len = W_hi - W_lo
    W_in_len = W_len // 4  # inner quarter [X/2, 5X/8) for detrended compression check

    A0 = [a for a in A if a < W_lo]
    A1 = [a for a in A if a >= W_lo]
    nA, n0, n1 = len(A), len(A0), len(A1)

    # Full-set saturation
    full_cnt = defaultdict(int)
    for i in range(nA):
        ai = A[i]
        for j in range(i, nA):
            full_cnt[ai + A[j]] += 1
    nS2_full = sum(1 for c in full_cnt.values() if c == 2)
    sat_full = (4.0 * nS2_full) / (nA * nA) if nA else 0.0

    # Prefix A0 sum spectrum
    r00 = bytearray(2 * X)
    for i in range(n0):
        ai = A0[i]
        for j in range(i, n0):
            r00[ai + A0[j]] += 1
    S2_0 = [s for s in range(X) if r00[s] == 2]
    U1_0 = [s for s in range(X) if r00[s] == 1]
    sat_0 = (4.0 * len(S2_0)) / (n0 * n0) if n0 else 0.0

    # 1. Exact M1 forward blocking histogram mu_fwd on W = [X/2, X)
    mu_fwd = array("I", [0]) * W_len
    for s in S2_0:
        if s < W_lo:
            continue
        hi = bisect_right(A0, s - W_lo)
        base_s = s - W_lo
        for idx in range(hi):
            mu_fwd[base_s - A0[idx]] += 1

    is_open = bytearray(W_len)
    U = []
    M_W = 0
    E_W = 0
    M_in = 0
    E_in = 0
    open_in = 0
    for off in range(W_len):
        c = mu_fwd[off]
        if c == 0:
            is_open[off] = 1
            U.append(W_lo + off)
            if off < W_in_len:
                open_in += 1
        else:
            M_W += c
            E_W += c * c
            if off < W_in_len:
                M_in += c
                E_in += c * c

    nU = len(U)
    open_pct = 100.0 * nU / W_len
    mu_bar = M_W / W_len
    cov_W = 1.0 - nU / W_len
    pois_W = 1.0 - math.exp(-mu_bar)
    eff_W = cov_W / pois_W if pois_W > 1e-12 else 0.0
    kap_W = (E_W / W_len) / (mu_bar * mu_bar + mu_bar) if mu_bar > 1e-12 else 0.0

    mu_in = M_in / W_in_len
    cov_in = 1.0 - open_in / W_in_len
    pois_in = 1.0 - math.exp(-mu_in)
    eff_in = cov_in / pois_in if pois_in > 1e-12 else 0.0
    kap_in = (E_in / W_in_len) / (mu_in * mu_in + mu_in) if mu_in > 1e-12 else 0.0

    # Assert A1 subset U
    for x in A1:
        assert is_open[x - W_lo] == 1, f"A1 element {x} was M1-blocked!"

    # 2. Exact G_{U_1} conflict graph on open set U
    cliques = {}
    tilde_deg = array("I", [0]) * W_len
    n_u1_hi = 0
    n_cliques_ge2 = 0
    sum_cs = 0
    max_cs = 0
    total_multi_pairs = 0

    for s in U1_0:
        if s < W_lo:
            continue
        n_u1_hi += 1
        hi = bisect_right(A0, s - W_lo)
        base_s = s - W_lo
        cs_list = []
        for idx in range(hi):
            off = base_s - A0[idx]
            if is_open[off]:
                cs_list.append(W_lo + off)
        c = len(cs_list)
        sum_cs += c
        if c > max_cs:
            max_cs = c
        if c >= 2:
            n_cliques_ge2 += 1
            total_multi_pairs += c * (c - 1) // 2
            cliques[s] = cs_list
            cm1 = c - 1
            for u in cs_list:
                tilde_deg[u - W_lo] += cm1

    # Assert A1 is an independent set of G_{U_1}
    A1_set = set(A1)
    for s, cs_list in cliques.items():
        hits = sum(1 for u in cs_list if u in A1_set)
        assert hits <= 1, f"A1 violates G_{{U_1}} independence at s={s}"

    mean_tilde_U = (sum(tilde_deg[u - W_lo] for u in U) / nU) if nU else 0.0

    def simple_deg(u: int) -> int:
        nbrs = set()
        for a in A0:
            cs = cliques.get(u + a)
            if cs is not None:
                nbrs.update(cs)
        nbrs.discard(u)
        return len(nbrs)

    if nU > 0:
        if nU <= 600:
            sample_U = U
        else:
            step = nU / 600.0
            sample_U = [U[int(i * step)] for i in range(600)]
        degs_U = [simple_deg(u) for u in sample_U]
        mean_d_U = sum(degs_U) / len(degs_U)
        p_U1 = mean_d_U / (nU - 1) if nU > 1 else 0.0
        cw_bound = (sum(1.0 / (1.0 + d) for d in degs_U) / len(degs_U)) * nU
        multi_ratio = mean_tilde_U / mean_d_U if mean_d_U > 1e-12 else 0.0
    else:
        mean_d_U = 0.0
        p_U1 = 0.0
        cw_bound = 0.0
        multi_ratio = 0.0

    mean_d_A1 = (sum(simple_deg(x) for x in A1) / n1) if n1 else 0.0

    # 3. Actual-tail causal attribution on W \ A1 (M1 / M2a / M2b / M3 / Slack)
    r01 = bytearray(2 * X)
    r11 = bytearray(2 * X)
    for a in A0:
        for b in A1:
            r01[a + b] += 1
    for i in range(n1):
        bi = A1[i]
        for j in range(i, n1):
            r11[bi + A1[j]] += 1

    act_m1 = W_len - nU
    act_m2a = 0
    act_m2b = 0
    act_m3 = 0
    act_slack = 0
    for u in U:
        if u in A1_set:
            continue
        hit_m2a = False
        hit_m2b = False
        hit_m3 = False
        for a in A0:
            s = a + u
            tot = r00[s] + r01[s] + r11[s]
            if tot >= 2:
                if r00[s] == 1 and r01[s] >= 1:
                    hit_m2a = True
                    break
                elif r00[s] == 0 and r01[s] >= 2:
                    hit_m2b = True
                else:
                    hit_m3 = True
        if hit_m2a:
            act_m2a += 1
            continue
        if hit_m2b:
            act_m2b += 1
            continue
        if not hit_m3:
            if r00[2 * u] + r01[2 * u] + r11[2 * u] >= 2:
                hit_m3 = True
            else:
                for b in A1:
                    s = b + u
                    if r00[s] + r01[s] + r11[s] >= 2:
                        hit_m3 = True
                        break
        if hit_m3:
            act_m3 += 1
        else:
            act_slack += 1

    # 4. Greedy-from-A0 continuation on W (clean causal split of U into M2a / M2b / M3 / Kept)
    g_r01 = bytearray(2 * X)
    g_r11 = bytearray(2 * X)
    G_tail = []
    gr_m2a = 0
    gr_m2b = 0
    gr_m3 = 0
    for u in U:
        hit_m2a = False
        hit_m2b = False
        hit_m3 = False
        for a in A0:
            s = a + u
            tot = r00[s] + g_r01[s] + g_r11[s]
            if tot >= 2:
                if r00[s] == 1 and g_r01[s] >= 1:
                    hit_m2a = True
                    break
                elif r00[s] == 0 and g_r01[s] >= 2:
                    hit_m2b = True
                else:
                    hit_m3 = True
        if hit_m2a:
            gr_m2a += 1
            continue
        if hit_m2b:
            gr_m2b += 1
            continue
        if not hit_m3:
            if r00[2 * u] + g_r01[2 * u] + g_r11[2 * u] >= 2:
                hit_m3 = True
            else:
                for b in G_tail:
                    s = b + u
                    if r00[s] + g_r01[s] + g_r11[s] >= 2:
                        hit_m3 = True
                        break
        if hit_m3:
            gr_m3 += 1
            continue
        # Admissible!
        G_tail.append(u)
        for a in A0:
            g_r01[a + u] += 1
        for b in G_tail:
            g_r11[b + u] += 1

    c_min, _ = base.uniform_c_min(A, X)
    c_min_log = c_min * math.sqrt(math.log(X))
    Ns = [16, 64, 256, 1024, 4096]
    ep = epair_profile(A, Ns)
    dt = time.time() - t0

    return {
        "name": name,
        "meta": meta,
        "nA": nA,
        "n0": n0,
        "n1": n1,
        "c_top": nA / math.sqrt(X),
        "c_min": c_min,
        "c_min_log": c_min_log,
        "sat_0": sat_0,
        "sat_full": sat_full,
        "nU": nU,
        "open_pct": open_pct,
        "mu_bar": mu_bar,
        "eff_W": eff_W,
        "kap_W": kap_W,
        "mu_in": mu_in,
        "eff_in": eff_in,
        "kap_in": kap_in,
        "n_u1_hi": n_u1_hi,
        "n_cliques_ge2": n_cliques_ge2,
        "mean_cs": (sum_cs / n_u1_hi) if n_u1_hi else 0.0,
        "max_cs": max_cs,
        "mean_d_U": mean_d_U,
        "mean_d_A1": mean_d_A1,
        "p_U1": p_U1,
        "multi_ratio": multi_ratio,
        "cw_bound": cw_bound,
        "act_split": (act_m1, act_m2a, act_m2b, act_m3, act_slack),
        "gr_tail": len(G_tail),
        "gr_split_U": (gr_m2a, gr_m2b, gr_m3, len(G_tail)),
        "ep": ep,
        "dt": dt,
    }


def run_horizon(X: int, detailed: bool):
    print("\n" + "#" * 96)
    print(f"### FORWARD BLOCKING & G_{{U_1}} AUDIT — HORIZON X = {X:,} (W = [{X//2:,}, {X:,})) ###")
    print("#" * 96)

    specs = [
        ("Greedy B_2[2]", lambda: (base.greedy_b22(X), "standard greedy")),
        ("Epoch-QP", lambda: base.build_epoch_qp(X)),
        ("Epoch-Prod", lambda: base.build_epoch_prod(X)),
        ("mB+H (Singer)", lambda: base.build_mb_plus_h(X)),
        ("Gap 4vB+H", lambda: build_gapped_4vb_plus_h(X)),
        ("Comp-Spec Ep", lambda: build_comp_spec_epoch(X)),
        ("U1-Min Greedy", lambda: build_u1_min_greedy(X)),
    ]

    results = []
    for name, fn in specs:
        A, meta = fn()
        res = analyze_forward(name, A, meta, X)
        results.append(res)

    print("\n1) Density, Saturation & Forward M1 Blocking (all IsB22=OK, A1 subset U=OK, A1 indep G_U1=OK):")
    print(
        "  Construction   | |A| (A0+A1) | c_min | c*√lnX | sat0  sat  | open% | mu_W  eff_W kap_W | eff_in kap_in"
    )
    print("  " + "-" * 102)
    for r in results:
        print(
            f"  {r['name']:14s} | {r['nA']:3d} ({r['n0']:3d}+{r['n1']:3d}) | "
            f"{r['c_min']:5.3f} | {r['c_min_log']:6.3f} | {r['sat_0']:5.3f} {r['sat_full']:5.3f} | "
            f"{r['open_pct']:5.1f}%| {r['mu_bar']:5.2f} {r['eff_W']:5.3f} {r['kap_W']:5.3f} | "
            f"{r['eff_in']:6.3f} {r['kap_in']:6.3f}"
        )

    print("\n2) U_1-Conflict Graph G_{U_1} on M1-Open Set U:")
    print(
        "  Construction   |   |U|  | clq>=2 (avg/max) |  d_U    d_A1  (A1/U) |  p_U1    mult | CaroWei | time"
    )
    print("  " + "-" * 102)
    for r in results:
        ratio = (r["mean_d_A1"] / r["mean_d_U"]) if r["mean_d_U"] > 1e-9 else 0.0
        print(
            f"  {r['name']:14s} | {r['nU']:6d} | {r['n_cliques_ge2']:6d} ({r['mean_cs']:4.2f}/{r['max_cs']:2d}) | "
            f"{r['mean_d_U']:6.1f} {r['mean_d_A1']:6.1f} ({ratio:4.2f}) | "
            f"{r['p_U1']:7.4f} {r['multi_ratio']:5.2f} | {r['cw_bound']:7.1f} | {r['dt']:4.2f}s"
        )

    if detailed:
        W_len = X // 2
        print("\n3) Causal Death Split on W=[X/2,X) — Actual Tail A1 vs. Greedy Continuation from A0:")
        print(
            "  Construction   | ACTUAL W: M1%   M2a%  M2b%   M3%  Slk% | GREEDY-FROM-A0 on U: |A1_gr|  M2a%  M2b%   M3%"
        )
        print("  " + "-" * 104)
        for r in results:
            m1, m2a, m2b, m3, slk = r["act_split"]
            gm2a, gm2b, gm3, gkept = r["gr_split_U"]
            denomU = max(1, r["nU"])
            print(
                f"  {r['name']:14s} |          {100*m1/W_len:5.1f} {100*m2a/W_len:5.1f} "
                f"{100*m2b/W_len:5.1f} {100*m3/W_len:5.1f} {100*slk/W_len:5.1f} | "
                f"                     {gkept:5d}   {100*gm2a/denomU:5.1f} {100*gm2b/denomU:5.1f} {100*gm3/denomU:5.1f}"
            )

        print("\n4) O'Bryant Mid-Scale Energy Profile E_pair(N)/N (Valley-Law Check):")
        print("  Construction   |   N=16    N=64   N=256  N=1024  N=4096 | meta")
        print("  " + "-" * 96)
        for r in results:
            ep = r["ep"]
            print(
                f"  {r['name']:14s} | {ep[16]:6.2f}  {ep[64]:6.2f}  {ep[256]:6.2f}  "
                f"{ep[1024]:6.2f}  {ep[4096]:6.2f} | {r['meta'][:44]}"
            )


def main():
    run_horizon(16384, detailed=False)
    run_horizon(65536, detailed=True)


if __name__ == "__main__":
    main()
