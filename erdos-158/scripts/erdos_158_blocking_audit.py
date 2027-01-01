#!/usr/bin/env python3
"""
Erdos Problem #158 — Multi-Scale Blocking Compression & Third-Order Energy Audit
Measures (j, k) rectangle matrix, exact dyadic M_2(j) partition, per-shell
blocking efficiency eff_ratio on W = [X/2, X), and third-order energy E(S_2(A), A)
across Greedy B_2[2], Epoch-QP, Epoch-Prod, and mB + H up to X = 262,144.
"""

import math
import time
from array import array
from bisect import bisect_left, bisect_right
from collections import defaultdict

try:
    import numpy as np
    HAS_NP = True
except ImportError:
    HAS_NP = False


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


_SINGER_CACHE = {}


def singer_diff_set(q: int):
    """Return exact Singer planar difference set H subset [0, v) for prime q, v = q^2+q+1."""
    if q in _SINGER_CACHE:
        return _SINGER_CACHE[q]
    assert is_prime(q), f"q={q} must be prime"
    v = q * q + q + 1
    # Search cubic f(x) = x^3 + c2*x^2 + c1*x + c0 over F_q for projective order v
    found = None
    for c2 in range(q):
        for c1 in range(q):
            for c0 in range(1, q):
                a0, a1, a2 = 1, 0, 0
                H = []
                ok = True
                for k in range(v):
                    if a2 == 0:
                        H.append(k)
                    if k > 0 and a1 == 0 and a2 == 0:
                        ok = False
                        break
                    # multiply by x mod (x^3 + c2 x^2 + c1 x + c0)
                    na0 = (-c0 * a2) % q
                    na1 = (a0 - c1 * a2) % q
                    na2 = (a1 - c2 * a2) % q
                    a0, a1, a2 = na0, na1, na2
                if ok and a1 == 0 and a2 == 0 and len(H) == q + 1:
                    found = sorted(H)
                    break
            if found is not None:
                break
        if found is not None:
            break
    assert found is not None, f"Failed to find Singer difference set for q={q}"
    # Verify exact planar difference set mod v
    diffs = set()
    for i in range(len(found)):
        for j in range(len(found)):
            if i != j:
                diffs.add((found[i] - found[j]) % v)
    assert len(diffs) == v - 1 and 0 not in diffs
    _SINGER_CACHE[q] = (v, found)
    return v, found


def greedy_sidon(limit: int):
    """Greedy Sidon (Mian-Chowla shifted to 0) in [0, limit)."""
    if limit <= 0:
        return []
    B = []
    used_diffs = bytearray(limit)
    for x in range(limit):
        ok = True
        for b in B:
            if used_diffs[x - b]:
                ok = False
                break
        if ok:
            for b in B:
                used_diffs[x - b] = 1
            B.append(x)
    return B


def greedy_sidon_count(count: int):
    """First `count` elements of greedy Sidon starting at 0."""
    B = []
    used_diffs = set()
    x = 0
    while len(B) < count:
        if all((x - b) not in used_diffs for b in B):
            for b in B:
                used_diffs.add(x - b)
            B.append(x)
        x += 1
    return B


def greedy_b22(X: int):
    """Exact greedy B_2[2] on [0, X)."""
    A = []
    sum_cnt = bytearray(2 * X)
    blocked = bytearray(X)
    for x in range(X):
        if blocked[x]:
            continue
        A.append(x)
        for idx, a in enumerate(A):
            s = a + x
            c = sum_cnt[s] + 1
            sum_cnt[s] = c
            if c == 2:
                # Only b < a yields s - b > x
                for j in range(idx):
                    t = s - A[j]
                    if t < X:
                        blocked[t] = 1
    return A


def filter_b22_extend(A_init, candidates, X: int):
    """Extend an existing sorted B_2[2] set A_init with sorted candidates > max(A_init)."""
    A = list(A_init)
    sum_cnt = bytearray(2 * X)
    n0 = len(A)
    for i in range(n0):
        ai = A[i]
        for j in range(i, n0):
            sum_cnt[ai + A[j]] += 1
    last = A[-1] if A else -1
    for x in candidates:
        if x <= last or x >= X:
            continue
        ok = True
        for a in A:
            if sum_cnt[a + x] >= 2:
                ok = False
                break
        if ok:
            A.append(x)
            last = x
            for a in A:
                sum_cnt[a + x] += 1
    return A


def build_mb_plus_h(X: int):
    """Best odd-prime Singer product vB + H subset [0, X) with greedy Sidon B."""
    best = None
    best_meta = None
    for q in [7, 11, 13, 17, 19, 23, 29, 31]:
        v, H = singer_diff_set(q)
        max_h = H[-1]
        if max_h >= X:
            continue
        b_lim = (X - 1 - max_h) // v + 1
        B = greedy_sidon(b_lim)
        A = sorted(v * b + h for b in B for h in H)
        if best is None or len(A) > len(best):
            best = A
            best_meta = (q, v, len(B), len(H))
    return best, f"q={best_meta[0]}, v={best_meta[1]}, |B|={best_meta[2]}, |H|={best_meta[3]}"


def build_epoch_qp(X: int):
    """Multi-scale Epoch-QP: Greedy seed on [0, 256) + quadratic-pencil lifts on [4^k, 4^{k+1})."""
    A = greedy_b22(min(256, X))
    odd_primes = [p for p in range(5, 60) if is_prime(p)]
    L = 256
    ep_info = []
    while L < X:
        R = min(4 * L, X)
        W = R - L
        chosen_p = None
        chosen_U = None
        for p in odd_primes:
            r = (p - 1) // 2
            U = greedy_sidon_count(r)
            m = 3 * p * p
            if m * U[-1] + 3 * p * p <= W:
                chosen_p = p
                chosen_U = U
            else:
                break
        if chosen_p is not None:
            p = chosen_p
            U = chosen_U
            m = 3 * p * p
            cands = []
            for c_idx, uc in enumerate(U):
                c = c_idx + 1
                base = L + m * uc
                for k in range(p):
                    val = base + 3 * p * k + (c * k * k) % p
                    if val < R:
                        cands.append(val)
            cands.sort()
            before = len(A)
            A = filter_b22_extend(A, cands, X)
            ep_info.append(f"p={p}({len(A)-before}/{len(cands)})")
        L = R
    return A, " ".join(ep_info)


def build_epoch_prod(X: int):
    """Multi-scale Epoch-Prod: Greedy seed on [0, 256) + Singer products on [4^k, 4^{k+1})."""
    A = greedy_b22(min(256, X))
    primes = [3, 5, 7, 11, 13, 17, 19, 23]
    L = 256
    ep_info = []
    while L < X:
        R = min(4 * L, X)
        W = R - L
        best_cands = []
        best_q = None
        for q in primes:
            v, H = singer_diff_set(q)
            if H[-1] >= W:
                continue
            b_lim = (W - 1 - H[-1]) // v + 1
            B = greedy_sidon(b_lim)
            cands = sorted(L + v * b + h for b in B for h in H)
            if len(cands) > len(best_cands):
                best_cands = cands
                best_q = q
        if best_cands:
            before = len(A)
            A = filter_b22_extend(A, best_cands, X)
            ep_info.append(f"q={best_q}({len(A)-before}/{len(best_cands)})")
        L = R
    return A, " ".join(ep_info)


def verify_and_extract_s2(A, X: int):
    """Strictly verify IsB22(A) and extract exact S_2(A) with (j_short, k_long, is_3ap) classification."""
    assert len(A) == len(set(A)), "Duplicate elements in A"
    assert all(0 <= a < X for a in A), "Element out of [0, X)"
    A = sorted(A)
    reps = defaultdict(list)
    n = len(A)
    for i in range(n):
        ai = A[i]
        for j in range(i, n):
            s = ai + A[j]
            reps[s].append((ai, A[j]))
            if len(reps[s]) > 2:
                raise AssertionError(f"NOT B_2[2]! sum {s} has reps {reps[s]}")

    s2_info = []  # list of (s, j_short, k_long, is_3ap, verts_tuple)
    for s, pairs in reps.items():
        if len(pairs) == 2:
            (a1, b1), (a2, b2) = pairs
            if a1 > a2:
                (a1, b1), (a2, b2) = (a2, b2), (a1, b1)
            assert a1 < a2 <= b2 < b1 and a1 + b1 == a2 + b2 == s
            if a2 == b2:
                d = a2 - a1
                j = d.bit_length() - 1
                s2_info.append((s, j, j, True, (a1, a2, b1)))
            else:
                d_short = a2 - a1
                d_long = b2 - a1
                assert d_short == b1 - b2 and d_long == b1 - a2 and 0 < d_short < d_long
                j = d_short.bit_length() - 1
                k = d_long.bit_length() - 1
                s2_info.append((s, j, k, False, (a1, a2, b2, b1)))
    return A, s2_info


def verify_dyadic_partition(A, s2_info, L: int):
    """Assert exact identity M_2(j) = |S2_3AP(j)| + 2|S2_rect(j,j)| + sum_{i<j}|S2(i,j)| + sum_{k>j}|S2(j,k)|."""
    diff_cnt = defaultdict(int)
    n = len(A)
    for i in range(n):
        ai = A[i]
        for j in range(i + 1, n):
            diff_cnt[A[j] - ai] += 1

    M2 = [0] * L
    for d, r in diff_cnt.items():
        if r >= 2:
            M2[d.bit_length() - 1] += r * (r - 1) // 2

    ap_cnt = [0] * L
    rect_mat = [[0] * L for _ in range(L)]
    for _, j, k, is_3ap, _ in s2_info:
        if is_3ap:
            ap_cnt[j] += 1
        else:
            rect_mat[j][k] += 1

    for j in range(L):
        rhs = ap_cnt[j] + 2 * rect_mat[j][j]
        for i in range(j):
            rhs += rect_mat[i][j]
        for k in range(j + 1, L):
            rhs += rect_mat[j][k]
        assert M2[j] == rhs, f"Partition mismatch at j={j}: M2={M2[j]} vs rhs={rhs}"

    return M2, ap_cnt, rect_mat


def uniform_c_min(A, X: int):
    """Exact c_min = min_{sqrt(X) <= n <= X} A(n)/sqrt(n) where A(n) = |A cap [0, n]|."""
    start = math.isqrt(X)
    if start * start < X:
        start += 1
    c_min = float("inf")
    arg_n = start
    # Count elements <= n using bisect_right
    check_pts = [start, X]
    for a in A:
        if a - 1 >= start:
            check_pts.append(a - 1)
    for n in check_pts:
        cnt = bisect_right(A, n)
        val = cnt / math.sqrt(n)
        if val < c_min:
            c_min = val
            arg_n = n
    return c_min, arg_n


def fft_diff_hist(S_list, A_list, X: int):
    """Exact histogram of s - a (shifted by +X, length 3*X) via numpy FFT."""
    # s in [0, 2X), a in [0, X) => s - a + X in (0, 3X)
    size = 1
    while size < 3 * X + 2:
        size <<= 1
    fS = np.zeros(size, dtype=np.float64)
    fA = np.zeros(size, dtype=np.float64)
    if S_list:
        fS[np.array(S_list, dtype=np.int64)] = 1.0
    if A_list:
        fA[X - np.array(A_list, dtype=np.int64)] = 1.0
    conv = np.fft.irfft(np.fft.rfft(fS) * np.fft.rfft(fA), n=size)
    hist = np.rint(conv[: 3 * X]).astype(np.int64)
    assert int(hist.sum()) == len(S_list) * len(A_list), "FFT precision check failed"
    return hist


def window_diff_hist_pure(S_list, A_sorted, W_lo: int, W_hi: int):
    """Pure-Python exact histogram of s - a on [W_lo, W_hi)."""
    W_len = W_hi - W_lo
    hist = array("I", [0]) * W_len
    for s in S_list:
        # Need W_lo <= s - a < W_hi  <=>  s - W_hi < a <= s - W_lo
        lo = bisect_right(A_sorted, s - W_hi)
        hi = bisect_right(A_sorted, s - W_lo)
        base = s - W_lo
        for idx in range(lo, hi):
            hist[base - A_sorted[idx]] += 1
    return hist


def global_energy_pure(S_list, A_sorted, X: int):
    """Pure-Python exact global E(S_2, A) = sum_x r_{S_2 - A}(x)^2 and |S_2 - A|."""
    hist = array("I", [0]) * (3 * X)
    for s in S_list:
        base = s + X
        for a in A_sorted:
            hist[base - a] += 1
    E = 0
    supp = 0
    for c in hist:
        if c:
            supp += 1
            E += c * c
    return E, supp


def audit_construction(name: str, A_raw, meta: str, X: int):
    t0 = time.time()
    L = X.bit_length() - 1
    A, s2_info = verify_and_extract_s2(A_raw, X)
    M2, ap_cnt, rect_mat = verify_dyadic_partition(A, s2_info, L)

    nA = len(A)
    nS2 = len(s2_info)
    n3ap = sum(ap_cnt)
    nRect = nS2 - n3ap
    c_top = nA / math.sqrt(X)
    c_min, arg_n = uniform_c_min(A, X)
    c_min_log = c_min * math.sqrt(math.log(X))

    # Vertex distinct short-side shell participation
    vert_shells = defaultdict(set)
    s2_by_j = [[] for _ in range(L)]
    all_s2 = []
    for s, j, k, is_3ap, verts in s2_info:
        s2_by_j[j].append(s)
        all_s2.append(s)
        for v in verts:
            vert_shells[v].add(j)
    mean_v_shells = sum(len(vert_shells[a]) for a in A) / nA if nA else 0.0
    max_v_shells = max((len(vert_shells[a]) for a in A), default=0)

    W_lo = X // 2
    W_hi = X
    W_len = W_hi - W_lo

    # Compute global E(S_2, A) and per-shell window histograms on W = [X/2, X)
    if HAS_NP:
        glob_hist = fft_diff_hist(all_s2, A, X)
        E_glob = int(np.sum(glob_hist * glob_hist))
        supp_glob = int(np.count_nonzero(glob_hist))
        mu_tot = glob_hist[X + W_lo : X + W_hi]
        shell_hists = {}
        for j in range(L):
            if s2_by_j[j]:
                h = fft_diff_hist(s2_by_j[j], A, X)
                shell_hists[j] = h[X + W_lo : X + W_hi]
    else:
        E_glob, supp_glob = global_energy_pure(all_s2, A, X)
        mu_tot = array("I", [0]) * W_len
        shell_hists = {}
        for j in range(L):
            if s2_by_j[j]:
                hj = window_diff_hist_pure(s2_by_j[j], A, W_lo, W_hi)
                shell_hists[j] = hj
                for idx in range(W_len):
                    mu_tot[idx] += hj[idx]

    # Window W summary & within-shell vs cross-shell excess variance decomposition
    if HAS_NP:
        M_W = int(mu_tot.sum())
        E_W = int(np.sum(mu_tot * mu_tot))
        cov_W = float(np.count_nonzero(mu_tot)) / W_len
    else:
        M_W = sum(mu_tot)
        E_W = sum(c * c for c in mu_tot)
        cov_W = sum(1 for c in mu_tot if c > 0) / W_len

    mu_bar_W = M_W / W_len
    pois_W = 1.0 - math.exp(-mu_bar_W)
    eff_W = cov_W / pois_W if pois_W > 0 else 0.0
    pois_E_W = W_len * (mu_bar_W * mu_bar_W + mu_bar_W)
    kappa_W = E_W / pois_E_W if pois_E_W > 0 else 0.0
    pz_cov_W = (M_W * M_W) / (W_len * E_W) if E_W > 0 else 0.0
    total_excess_var = (E_W / W_len) - mu_bar_W * mu_bar_W - mu_bar_W

    shell_rows = []
    within_excess_var = 0.0
    shell_means = {}
    for j in sorted(shell_hists.keys()):
        hj = shell_hists[j]
        if HAS_NP:
            Mj = int(hj.sum())
            Ej = int(np.sum(hj * hj))
            cov_j = float(np.count_nonzero(hj)) / W_len
        else:
            Mj = sum(hj)
            Ej = sum(c * c for c in hj)
            cov_j = sum(1 for c in hj if c > 0) / W_len
        mu_j = Mj / W_len
        shell_means[j] = mu_j
        pois_j = 1.0 - math.exp(-mu_j)
        eff_j = cov_j / pois_j if pois_j > 1e-12 else 0.0
        ex_j = (Ej / W_len) - mu_j * mu_j - mu_j
        within_excess_var += ex_j
        denom_j = mu_j * mu_j + mu_j
        kappa_j = (Ej / W_len) / denom_j if denom_j > 1e-12 else 0.0
        shell_rows.append((j, len(s2_by_j[j]), M2[j], mu_j, cov_j, eff_j, kappa_j, ex_j))

    cross_cov_sum = total_excess_var - within_excess_var

    # Top cross-shell covariance pairs (j1 < j2)
    active_js = [j for j in sorted(shell_hists.keys()) if shell_means[j] >= 0.05]
    cross_pairs = []
    for idx1 in range(len(active_js)):
        j1 = active_js[idx1]
        h1 = shell_hists[j1]
        m1 = shell_means[j1]
        for idx2 in range(idx1 + 1, len(active_js)):
            j2 = active_js[idx2]
            h2 = shell_hists[j2]
            m2 = shell_means[j2]
            if HAS_NP:
                dot = float(np.dot(h1, h2)) / W_len
            else:
                dot = sum(h1[i] * h2[i] for i in range(W_len)) / W_len
            cov12 = dot - m1 * m2
            cross_pairs.append((cov12, j1, j2, m1, m2))
    cross_pairs.sort(key=lambda t: -abs(t[0]))

    dt = time.time() - t0
    print("=" * 86)
    print(f"[{name}]  X={X} (L={L})  |  {meta}  |  IsB22=OK  M2_partition=EXACT  ({dt:.2f}s)")
    print("-" * 86)
    print(
        f"|A|={nA}  c_top={c_top:.3f}  c_min={c_min:.3f} (at n={arg_n})  "
        f"c_min*sqrt(ln X)={c_min_log:.3f}"
    )
    sat_ratio = nS2 / (nA * nA / 4.0) if nA else 0.0
    print(
        f"|S2|={nS2} (3-AP={n3ap}, Rect={nRect}, sat={sat_ratio:.3f})  "
        f"vert_shells: mean={mean_v_shells:.2f}, max={max_v_shells}"
    )
    avg_hit = E_glob / (nS2 * nA) if (nS2 and nA) else 0.0
    glob_comp = E_glob / ((nS2 * nA) ** 2 / X) if (nS2 and nA) else 0.0
    cs_supp = ((nS2 * nA) ** 2 / E_glob) if E_glob else 0.0
    print(
        f"GLOBAL E(S2,A)={E_glob:,}  |S2-A|={supp_glob:,}  "
        f"E/(|S2||A|)={avg_hit:.2f}  E/(|S2|^2|A|^2/X)={glob_comp:.3f}  "
        f"CS_supp/actual={cs_supp/supp_glob if supp_glob else 0:.3f}"
    )
    print(
        f"WINDOW W=[X/2,X): mu_bar={mu_bar_W:.2f}  cov={100*cov_W:.2f}%  "
        f"eff_ratio={eff_W:.3f}  kappa_W={kappa_W:.3f}  PZ_lb={100*pz_cov_W:.2f}%"
    )
    print(
        f"EXCESS VAR DECOMP on W: total={total_excess_var:+.3f}  "
        f"within_shell={within_excess_var:+.3f}  cross_shell(2*sum_j1<j2)={cross_cov_sum:+.3f}"
    )
    if cross_pairs:
        top_str = ", ".join(
            f"({j1},{j2}):{c:+.3f}" for c, j1, j2, _, _ in cross_pairs[:6]
        )
        print(f"TOP CROSS-SHELL COV(mu_j1, mu_j2): {top_str}")

    print("\n  Per-shell blocking on W=[X/2,X) (grouped by short-side shell j):")
    print("   j |  |S2_j| |   M2(j) |  mu_bar_j |   cov_j | eff_ratio | kappa_j | excess_var_j")
    for j, cnt_j, m2_j, mu_j, cov_j, eff_j, kap_j, ex_j in shell_rows:
        if cnt_j > 0:
            print(
                f"  {j:2d} | {cnt_j:7d} | {m2_j:7d} | {mu_j:9.3f} | {100*cov_j:6.2f}% | "
                f"{eff_j:9.3f} | {kap_j:7.3f} | {ex_j:+12.3f}"
            )

    # Compact (j, k) rectangle matrix (only active rows/cols)
    active_rows = [j for j in range(L) if any(rect_mat[j][k] > 0 for k in range(j, L))]
    if active_rows:
        min_j = active_rows[0]
        max_k = max(
            k for j in active_rows for k in range(j, L) if rect_mat[j][k] > 0
        )
        cols = list(range(min_j, max_k + 1))
        print(f"\n  (j, k) Rectangle Matrix |S2^rect(j, k)| (rows=short j, cols=long k, j={min_j}..{active_rows[-1]}):")
        hdr = "  j\\k|" + "".join(f"{k:6d}" for k in cols)
        print(hdr)
        print("  ---+" + "------" * len(cols))
        for j in range(min_j, active_rows[-1] + 1):
            row_tot = sum(rect_mat[j][k] for k in range(j, L))
            if row_tot == 0:
                continue
            cells = []
            for k in cols:
                if k < j:
                    cells.append("     .")
                else:
                    v = rect_mat[j][k]
                    cells.append(f"{v:6d}" if v else "     -")
            print(f"  {j:2d} |" + "".join(cells))
    print()


def main():
    print(f"Backend: {'numpy FFT' if HAS_NP else 'pure Python array+bisect'}")
    for X in [65536, 262144]:
        print("\n" + "#" * 86)
        print(f"### HORIZON X = {X:,} (2^{X.bit_length()-1}) ###")
        print("#" * 86)
        A_gr = greedy_b22(X)
        audit_construction("Greedy B_2[2]", A_gr, "standard greedy on [0, X)", X)

        A_qp, meta_qp = build_epoch_qp(X)
        audit_construction("Epoch-QP B_2[2]", A_qp, meta_qp, X)

        A_ep, meta_ep = build_epoch_prod(X)
        audit_construction("Epoch-Prod B_2[2]", A_ep, meta_ep, X)

        A_mb, meta_mb = build_mb_plus_h(X)
        audit_construction("mB + H (Singer)", A_mb, meta_mb, X)


if __name__ == "__main__":
    main()
