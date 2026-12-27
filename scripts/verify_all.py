#!/usr/bin/env python3
"""
Complete independent verification script for:
  Resolution of Conjecture 10.3 (first part) and Remark 10.6 of
  Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934v1).

Verifies:
  1. Exhaustive small-n brute-force checks of all definitions, bijections,
     and injections (Transfer Lemma, Prop 1, Lemma 1, Lemma 2, Lemma 3,
     and the head-plus-tail decompositions for even and odd n).
  2. Exact rational (Fraction) verification of the tail bounds at the
     fixed parameters for Theorem 1 (J=8, m0=2000) and Theorem 2
     (J=8, m0=2400, D=9, S=49).
  3. Exact O(M^2) dynamic-programming verification over the full finite
     ranges: 1 <= m <= 2500 for Theorem 1 and 1 <= n <= 5001 (odd) for
     Theorem 2, plus summary tables for the paper.
"""

from collections import Counter
from fractions import Fraction
import math


def all_partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in all_partitions(n - first, first):
            yield (first,) + rest


def conj(lam):
    if not lam:
        return ()
    return tuple(sum(1 for x in lam if x >= k) for k in range(1, lam[0] + 1))


def mult(lam, k):
    return sum(1 for x in lam if x == k)


def is_q_od_eu_A(lam):
    if any(x < 2 for x in lam):
        return False
    odds = [x for x in lam if x % 2 == 1]
    evens = [x for x in lam if x % 2 == 0]
    if not odds:
        return False
    if len(odds) != len(set(odds)):
        return False
    return all(o < e for o in odds for e in evens)


def is_q_eu_od_A(lam):
    if any(x < 2 for x in lam):
        return False
    odds = [x for x in lam if x % 2 == 1]
    evens = [x for x in lam if x % 2 == 0]
    if len(odds) != len(set(odds)):
        return False
    return all(e < o for e in evens for o in odds)


def transfer_map(lam):
    odds = sorted([x for x in lam if x % 2 == 1], reverse=True)
    evens = sorted([x for x in lam if x % 2 == 0], reverse=True)
    if not evens:
        return tuple(odds)
    a, b = len(evens), len(odds)
    r = min(a, b)
    shifts = [2 * (r - i) - 1 for i in range(r)]  # 2r-1, ..., 1
    upper = [evens[i] + shifts[i] for i in range(r)] + odds[: b - r]
    lower = evens[r:] + [odds[b - r + i] - shifts[i] for i in range(r)]
    return tuple(sorted(upper + lower, reverse=True))


def p_le_table(max_k, max_n):
    tab = {}
    for k in range(0, max_k + 1):
        dp = [0] * (max_n + 1)
        dp[0] = 1
        for j in range(1, k + 1):
            for s in range(j, max_n + 1):
                dp[s] += dp[s - j]
        tab[k] = dp
    return tab


def c_pge_table(max_s, max_L):
    tab = {}
    for s in range(3, max_s + 1):
        dp = [0] * (max_L + 1)
        dp[0] = 1
        for j in range(1, s - 1):
            for u in range(j, max_L + 1):
                dp[u] += dp[u - j]
        pref = [0] * (max_L + 2)
        for i in range(max_L + 1):
            pref[i + 1] = pref[i] + dp[i]
        tab[s] = pref  # tab[s][L] = sum_{u=0}^{L-1} p_{<= s-2}(u)
    return tab


def verify_small_brute_force():
    print("=== [1] Exhaustive Small-n Brute-Force Verification ===")
    # 1a. Transfer lemma (even n = 2m, 1 <= m <= 11)
    for m in range(1, 12):
        n = 2 * m
        P_n = list(all_partitions(n))
        Q_od = [lam for lam in P_n if is_q_od_eu_A(lam)]
        Q_eu = [lam for lam in P_n if is_q_eu_od_A(lam)]
        imgs = set()
        for lam in Q_od:
            img = transfer_map(lam)
            assert sum(img) == n
            assert is_q_eu_od_A(img), f"Transfer left Q_eu^od: {lam} -> {img}"
            assert any(x % 2 == 1 for x in img), f"Transfer hit pure-even: {lam} -> {img}"
            assert img not in imgs, f"Transfer collision: {lam} -> {img}"
            imgs.add(img)
        pure_ev = sum(1 for lam in Q_eu if all(x % 2 == 0 for x in lam))
        assert pure_ev == sum(1 for _ in all_partitions(m))
        assert len(Q_od) + pure_ev <= len(Q_eu)
    print("  [OK] Transfer Lemma (thm:q4): strictly 1-to-1 and disjoint from pure-even (n=2..22)")

    # 1b. Proposition 1 exact formulas (n=1..31)
    ple = p_le_table(16, 20)
    p_vals = [sum(1 for _ in all_partitions(u)) for u in range(20)]
    for m in range(1, 16):
        # Even n = 2m
        q_eu_ev = sum(1 for lam in all_partitions(2 * m) if is_q_eu_od_A(lam))
        form_ev = p_vals[m] + sum(
            p_vals[m - 2 * k * k] - ple[2 * k - 1][m - 2 * k * k]
            for k in range(1, m + 1)
            if m >= 2 * k * k
        )
        assert q_eu_ev == form_ev, f"Prop 1 even mismatch at m={m}: {q_eu_ev} vs {form_ev}"
        # Odd n = 2m + 1
        q_eu_od = sum(1 for lam in all_partitions(2 * m + 1) if is_q_eu_od_A(lam))
        form_od = sum(
            p_vals[m - 2 * k * k - 2 * k] - ple[2 * k][m - 2 * k * k - 2 * k]
            for k in range(0, m + 1)
            if m >= 2 * k * k + 2 * k
        )
        assert q_eu_od == form_od, f"Prop 1 odd mismatch at m={m}: {q_eu_od} vs {form_od}"
        # Check Prop 1 lower bound for m >= 5
        if m >= 5:
            pge2_m = sum(1 for lam in all_partitions(m) if all(x >= 2 for x in lam))
            assert 2 * p_vals[m] <= q_eu_od + 4 * pge2_m + m
    print("  [OK] Proposition 1 exact identities & lower bound (m=1..15)")

    # 1c. Lemma 1 (p_{>=s}) for s in {3,4,5}, r in s..20
    for s in [3, 4, 5]:
        for r in range(s, 21):
            P_r = list(all_partitions(r))
            P_ge = [lam for lam in P_r if all(x >= s for x in lam)]
            for T in range(s, min(r + 2, 12)):
                c1_imgs = set()
                c1_parts = [lam for lam in P_ge if lam[0] >= T]
                for lam in c1_parts:
                    for rho in all_partitions(lam[0], s - 1):
                        img = tuple(sorted(lam[1:] + rho, reverse=True))
                        assert img not in c1_imgs
                        c1_imgs.add(img)
                assert len(c1_parts) * ple[s - 1][T] <= len(c1_imgs) <= len(P_r)

                c2_imgs = set()
                c2_parts = [lam for lam in P_ge if lam[0] <= T - 1]
                L = (r + T - 2) // (T - 1)
                def gen_tups(idx, rem):
                    if idx > s - 2:
                        yield ()
                        return
                    for d in range(rem // idx + 1):
                        for rest in gen_tups(idx + 1, rem - idx * d):
                            yield (d,) + rest
                tups = list(gen_tups(1, L - 1))
                for lam in c2_parts:
                    mu = conj(lam)
                    assert len(mu) >= s and all(mu[i] == mu[0] for i in range(s)) and mu[0] >= L
                    for ds in tups:
                        S_tot = sum((i + 1) * ds[i] for i in range(s - 2))
                        Sk = [sum(ds[k:]) for k in range(s - 2)]
                        new_top = [mu[0] + Sk[k] for k in range(s - 2)] + [mu[0], mu[0] - S_tot]
                        assert mu[0] - S_tot >= 1
                        tau = tuple(sorted(new_top + list(mu[s:]), reverse=True))
                        assert tau not in c2_imgs
                        c2_imgs.add(tau)
                assert len(c2_parts) * len(tups) <= len(c2_imgs) <= len(P_r)
    print("  [OK] Lemma 1 injections (s=3,4,5; r=s..20)")

    # 1d. Lemma 2 (V_J^*) for J in {4,5,6}, m in J+2..21
    for J in [4, 5, 6]:
        parts_c1 = [4, 9] + [2 * i for i in range(4, J + 1)]
        for m in range(J + 2, 22):
            P_m = list(all_partitions(m))
            V_m = [
                nu for nu in P_m
                if all(mult(nu, i) <= 1 for i in range(2, J + 1))
                and mult(nu, 1) <= nu[0] // 2 + 1
            ]
            for T in range(J + 1, min(m + 2, 16)):
                def gen_q(idx, rem):
                    if idx == len(parts_c1):
                        if rem == 0:
                            yield ()
                        return
                    w = parts_c1[idx]
                    for q in range(rem // w + 1):
                        for rest in gen_q(idx + 1, rem - q * w):
                            yield (q,) + rest
                c1_imgs = set()
                c1_nus = [nu for nu in V_m if nu[0] >= T]
                for nu in c1_nus:
                    for qs in gen_q(0, nu[0]):
                        added = [2] * (2 * qs[0]) + [3] * (3 * qs[1])
                        for ii, i in enumerate(range(4, J + 1)):
                            added += [i] * (2 * qs[2 + ii])
                        omega = tuple(sorted(list(nu[1:]) + added, reverse=True))
                        assert omega not in c1_imgs
                        c1_imgs.add(omega)
                L = (m + T - 2) // (T - 1)
                M = L - (T + 1) // 2 - (J - 1)
                if M >= 1:
                    B = (M - 1) // 2
                    def gen_ds(i, rem):
                        if i >= J:
                            yield ()
                            return
                        for d in range(rem // i + 1):
                            for rest in gen_ds(i + 1, rem - i * d):
                                yield (d,) + rest
                    ds_list = list(gen_ds(2, B))
                    c2_imgs_bit = set()
                    c2_nus = [nu for nu in V_m if nu[0] <= T - 1]
                    for nu in c2_nus:
                        mu = conj(nu)
                        assert len(mu) >= J + 1 and mu[J] >= M
                        bit = (mu[J - 1] == mu[J])
                        for ds in ds_list:
                            S_tot = sum(2 * (i + 2) * ds[i] for i in range(J - 2))
                            Sk = [sum(2 * ds[r] for r in range(k - 2, J - 2)) for k in range(2, J)]
                            S1 = Sk[0] if Sk else 0
                            new_parts = (
                                [mu[0] + S1]
                                + [mu[k] + Sk[k - 1] for k in range(1, J - 1)]
                                + [mu[J - 1], mu[J] - S_tot]
                            )
                            assert mu[J] - S_tot >= 1
                            tau = tuple(sorted(new_parts + list(mu[J + 1:]), reverse=True))
                            key = (tau, bit)
                            assert key not in c2_imgs_bit
                            c2_imgs_bit.add(key)
                    assert len(c2_nus) * len(ds_list) <= 2 * len(P_m)
    print("  [OK] Lemma 2 injections (J=4,5,6; m=J+2..21)")

    # 1e. Lemma 3 (Part A, Part B, Part C) on r=1..20
    for r in range(1, 21):
        P_r = list(all_partitions(r))
        P_ge2 = [lam for lam in P_r if all(x >= 2 for x in lam)]
        # Part A: delete 1 copy of distinct part d, insert d ones
        imgs_a = set()
        for lam in P_ge2:
            for d in set(lam):
                lst = list(lam)
                lst.remove(d)
                lst += [1] * d
                omega = tuple(sorted(lst, reverse=True))
                assert omega not in imgs_a
                imgs_a.add(omega)
        # Part B: |{D(lam) = u}| <= comb(r-1, u-1) * (2 * isqrt(r))^u
        sr = math.isqrt(r)
        for u in range(1, r + 1):
            cnt_u = sum(1 for lam in P_ge2 if len(set(lam)) == u)
            ub = math.comb(r - 1, u - 1) * ((2 * sr) ** u)
            assert cnt_u <= ub, f"Lemma 3B failed at r={r}, u={u}: {cnt_u} > {ub}"
            # Also check relaxed bound <= 2^u * r^{(3u-1)//2} / (u-1)!
            ub2 = Fraction(2 ** u * (r ** ((3 * u - 1) // 2)), math.factorial(u - 1))
            assert cnt_u <= ub2
        # Part C: comb(r + S - 1, S - 1) <= S! * p(r) and r^{S-1} <= S! * (S-1)! * p(r)
        for S in range(1, 8):
            assert math.comb(r + S - 1, S - 1) <= math.factorial(S) * len(P_r)
            assert r ** (S - 1) <= math.factorial(S) * math.factorial(S - 1) * len(P_r)
    print("  [OK] Lemma 3 Parts A, B, C (r=1..20)")

    # 1f. Tail maps for Q_od^eu_A(2m) and Q_od^eu_A(2m+1) with J=8
    J = 8
    for n in range(1, 28):
        m = n // 2
        tail_keys = set()
        for lam in all_partitions(n):
            if not is_q_od_eu_A(lam):
                continue
            odds = sorted([x for x in lam if x % 2 == 1], reverse=True)
            evens = sorted([x for x in lam if x % 2 == 0], reverse=True)
            cs = [(o - 1) // 2 for o in odds]
            ds = [e // 2 for e in evens]
            if cs[0] >= J:
                k = len(cs) // 2
                eps = 1 if cs[-1] == 1 else 0
                nu = tuple(sorted(ds + [c for c in cs if c > 1] + [1] * (k + eps), reverse=True))
                assert sum(nu) == m
                assert all(mult(nu, i) <= 1 for i in range(2, J + 1))
                assert mult(nu, 1) <= nu[0] // 2 + 1
                key = (nu, eps)
                assert key not in tail_keys
                tail_keys.add(key)
    print("  [OK] Head-plus-Tail map (even & odd, J=8, n=1..27)")


def verify_exact_tail_bounds():
    print("\n=== [2] Exact Rational Verification of Tail Bounds ===")
    ple = p_le_table(10, 100)
    cpge = c_pge_table(10, 100)

    def exact_B_pge(s, r, T):
        L = (r + T - 2) // (T - 1)
        v1 = ple[s - 1][T]
        v2 = cpge[s][L]
        return Fraction(1, v1) + Fraction(1, v2), (L, v1, v2)

    def exact_B_V(J, m0, T):
        parts = [4, 9] + [2 * i for i in range(4, J + 1)]
        dp = [0] * (T + 4)
        dp[0] = 1
        for pt in parts:
            for s in range(pt, T + 4):
                dp[s] += dp[s - pt]
        v1 = min(dp[T], dp[T + 1], dp[T + 2], dp[T + 3])
        L = (m0 + T - 2) // (T - 1)
        M = L - (T + 1) // 2 - (J - 1)
        B = (M - 1) // 2
        assert M >= 1
        dp2 = [0] * (B + 1)
        dp2[0] = 1
        for i in range(2, J):
            for s in range(i, B + 1):
                dp2[s] += dp2[s - i]
        v2 = sum(dp2)
        return Fraction(1, v1) + Fraction(2, v2), (v1, L, M, B, v2, dp[T:T + 4])

    # Theorem 1: J=8, m0=2000 (evaluated directly at r = m0)
    J1, m0_1 = 8, 2000
    Ts_1 = [58, 61, 56, 56, 54, 54]
    TV_1 = 40
    print(f"\n--- Theorem 1 (Even n=2m, all m >= {m0_1}, J={J1}, evaluated at r = m0) ---")
    head1 = Fraction(0)
    for idx, j in enumerate(range(2, J1)):
        T = Ts_1[idx]
        bj, (L, v1, v2) = exact_B_pge(j + 1, m0_1, T)
        term = Fraction(2 ** (j - 2), 1) * bj
        head1 += term
        print(f"  j={j} (s={j+1}): T={T}, L={L}, p_<={j}(T)={v1:5d}, C_{j+1}(L)={v2:5d}, 2^{j-2}*B={float(term):.8f}")
    bV1, (v1, L, M, B, v2, c1s) = exact_B_V(J1, m0_1, TV_1)
    tot1 = 4 * (head1 + 2 * bV1)
    print(f"  Tail V_8: T={TV_1}, c1(40..43)={c1s}, v1={v1}, L={L}, M={M}, B={B}, v2={v2}, B_V={float(bV1):.8f}, 2*B_V={float(2*bV1):.8f}")
    print(f"  EXACT Fraction 4*(head + 2*B_V): num/den bits=({tot1.numerator.bit_length()}, {tot1.denominator.bit_length()}), float={float(tot1):.8f} < 1: {tot1 < 1}")
    print(f"  EXACT margin (1 - RHS): {float(1 - tot1):.8f} (strict pos: {1 - tot1 > 0})")
    assert tot1 < 1

    # Theorem 2: J=8, m0=2400, D=9, S=49 (Lemma 1 evaluated directly at r = m0)
    J2, m0_2, D, S = 8, 2400, 9, 49
    Ts_2 = [64, 67, 62, 62, 60, 60]
    TV_2 = 40
    print(f"\n--- Theorem 2 (Odd n=2m+1, all m >= {m0_2} [n >= {2*m0_2+1}], J={J2}, D={D}, S={S}, r = m0) ---")
    r0 = m0_2 - 1
    b2 = Fraction(1, D)
    print(f"  Lemma 3 at r0={r0}, D={D}, S={S}:")
    for u in range(1, D):
        exp = S - 1 - (3 * u - 1) // 2
        assert exp > 0
        term = Fraction(math.factorial(S) * math.factorial(S - 1) * (2 ** u), math.factorial(u - 1) * (r0 ** exp))
        b2 += term
        print(f"    u={u}: exp={exp:2d}, term={float(term):.6e}")
    print(f"  EXACT B2(2399; 9, 49) = {float(b2):.8f}")
    pen_m = Fraction(math.factorial(S) * math.factorial(S - 1), m0_2 ** (S - 2))
    print(f"  EXACT m/p(m) bound (pen_m) = {float(pen_m):.6e}")

    head2 = b2
    for idx, j in enumerate(range(2, J2)):
        T = Ts_2[idx]
        bj, (L, v1, v2) = exact_B_pge(j + 1, m0_2, T)
        term = Fraction(2 ** (j - 2), 1) * bj
        head2 += term
        print(f"  j={j} (s={j+1}): T={T}, L={L}, p_<={j}(T)={v1:5d}, C_{j+1}(L)={v2:5d}, 2^{j-2}*B={float(term):.8f}")
    bV2, (v1, L, M, B, v2, c1s) = exact_B_V(J2, m0_2, TV_2)
    rhs2 = 5 * (head2 + 2 * bV2)
    lhs2 = Fraction(2) - 4 * b2 - pen_m
    print(f"  Tail V_8: T={TV_2}, c1(40..43)={c1s}, v1={v1}, L={L}, M={M}, B={B}, v2={v2}, B_V={float(bV2):.8f}, 2*B_V={float(2*bV2):.8f}")
    print(f"  EXACT RHS = 5*(head + 2*B_V) = {float(rhs2):.8f}")
    print(f"  EXACT LHS = 2 - 4*B2 - pen_m = {float(lhs2):.8f}")
    print(f"  EXACT margin (LHS - RHS): {float(lhs2 - rhs2):.8f} (strict pos: {lhs2 > rhs2})")
    assert rhs2 < lhs2


def verify_finite_dp():
    print("\n=== [3] Dual Independent Exact O(M^2) DP Verification (1 <= n <= 5001) ===")
    N = 5002
    M = N // 2  # 2501

    # --- Algorithm A: direct part-scan DP on n = 0..N ---
    odd_all = [0] * (N + 1)
    odd_all[0] = 1
    q_od = [0] * (N + 1)
    for x in range(3, N + 1):
        if x % 2 == 1:
            for s in range(N, x - 1, -1):
                d = odd_all[s - x]
                odd_all[s] += d
                q_od[s] += d
        else:
            for s in range(x, N + 1):
                q_od[s] += q_od[s - x]

    ev_only = [0] * (N + 1)
    ev_only[0] = 1
    has_odd = [0] * (N + 1)
    for x in range(2, N + 1):
        if x % 2 == 0:
            for s in range(x, N + 1):
                ev_only[s] += ev_only[s - x]
        else:
            for s in range(N, x - 1, -1):
                has_odd[s] += has_odd[s - x] + ev_only[s - x]
    q_eu = [ev_only[s] + has_odd[s] for s in range(N + 1)]

    # --- Algorithm B: independent half-size m-coordinate DP ---
    # B1. Compute p(m) and p_{<= k}(m) for all needed k (max k with 2k^2 <= M is 35).
    p_m = [0] * (M + 1)
    p_m[0] = 1
    max_k = 0
    while 2 * (max_k + 1) ** 2 <= M:
        max_k += 1
    max_K = 2 * max_k
    p_le_m = {}
    for k in range(1, max_K + 1):
        for s in range(k, M + 1):
            p_m[s] += p_m[s - k]
        p_le_m[k] = p_m[:]
    p_le_m[0] = [1] + [0] * M
    for k in range(max_K + 1, M + 1):
        for s in range(k, M + 1):
            p_m[s] += p_m[s - k]

    # B2. q_eu^od(2m) and q_eu^od(2m+1) via exact Proposition 1.4 formulas!
    q_eu_B = [0] * (N + 1)
    for m in range(0, M + 1):
        # Even n = 2m
        val_ev = p_m[m]
        k = 1
        while 2 * k * k <= m:
            r = m - 2 * k * k
            val_ev += p_m[r] - p_le_m[2 * k - 1][r]
            k += 1
        q_eu_B[2 * m] = val_ev
        # Odd n = 2m + 1
        if 2 * m + 1 <= N:
            val_od = 0
            k = 0
            while 2 * k * k + 2 * k <= m:
                r = m - 2 * k * k - 2 * k
                val_od += p_m[r] - p_le_m[2 * k][r]
                k += 1
            q_eu_B[2 * m + 1] = val_od

    # B3. q_od^eu(2m) and q_od^eu(2m+1) via E, O subset-parity recurrence in m-coordinates!
    # E_j[s] = sum over even-size S subset {1..j} of x^{sum(S) + |S|/2}
    # O_j[s] = sum over odd-size  S subset {1..j} of x^{sum(S) + (|S|+1)/2}
    # For c_1 = j >= 1:
    #   even n = 2m:   contribution = x^j * O_{j-1}(x) / (x^{j+1}; x)_inf  (for j >= 2)
    #   odd  n = 2m+1: contribution = x^j * E_{j-1}(x) / (x^{j+1}; x)_inf  (for j >= 1)
    E = [0] * (M + 1)
    E[0] = 1
    O = [0] * (M + 1)
    A_ev = [0] * (M + 1)
    A_od = [0] * (M + 1)
    for r in range(2, M + 1):
        c1 = r - 1  # r = c1 + 1 is the smallest allowed even half-part d
        for s in range(c1, M + 1):
            A_ev[s] += O[s - c1]
            A_od[s] += E[s - c1]
        for s in range(r, M + 1):
            A_ev[s] += A_ev[s - r]
            A_od[s] += A_od[s - r]
        # Update E, O with element i = c1
        new_E = E[:]
        new_O = O[:]
        for s in range(c1, M + 1):
            new_E[s] += O[s - c1]
        for s in range(c1 + 1, M + 1):
            new_O[s] += E[s - c1 - 1]
        E, O = new_E, new_O
    q_od_B = [0] * (N + 1)
    for m in range(1, M + 1):
        q_od_B[2 * m] = A_ev[m]
        if 2 * m + 1 <= N:
            q_od_B[2 * m + 1] = A_od[m]

    # Assert exact bit-for-bit equality between Algorithm A and Algorithm B!
    for n in range(1, N):
        assert q_eu[n] == q_eu_B[n], f"Algo A vs B mismatch for q_eu at n={n}: {q_eu[n]} vs {q_eu_B[n]}"
        assert q_od[n] == q_od_B[n], f"Algo A vs B mismatch for q_od at n={n}: {q_od[n]} vs {q_od_B[n]}"
    for m in range(0, M + 1):
        assert ev_only[2 * m] == p_m[m], f"p(m) mismatch at m={m}"
    print(f"  [OK] Algorithm A and Algorithm B agree identically for ALL 1 <= n <= {N - 1}!")

    # Verify against brute force for n=1..20
    for n in range(1, 21):
        bf_od = sum(1 for lam in all_partitions(n) if is_q_od_eu_A(lam))
        bf_eu = sum(1 for lam in all_partitions(n) if is_q_eu_od_A(lam))
        assert q_od[n] == bf_od, f"DP q_od mismatch at n={n}"
        assert q_eu[n] == bf_eu, f"DP q_eu mismatch at n={n}"
    print("  [OK] Both algorithms agree with brute-force enumeration for n = 1..20!")

    # Theorem 1 finite check: p(m) > 4*q_od(2m) for 1 <= m <= 2500
    for m in range(1, 2501):
        assert ev_only[2 * m] > 4 * q_od[2 * m], f"Theorem 1 fails at m={m}"
        assert q_eu[2 * m] > 5 * q_od[2 * m], f"Conj 10.3(a) fails at n={2*m}"
    max_ratio_m = max(range(1, 2501), key=lambda m: Fraction(4 * q_od[2 * m], ev_only[2 * m]))
    print(f"  [OK] p(m) > 4*q_od(2m) for all 1 <= m <= 2500 (max ratio {4*q_od[2*max_ratio_m]}/{ev_only[2*max_ratio_m]} at m={max_ratio_m})")

    # Theorem 2 finite check: odd 1..59 fail, odd 61..5001 hold
    for n in range(1, 60, 2):
        assert q_eu[n] <= 5 * q_od[n], f"Unexpected odd pass at n={n}"
    for n in range(61, 5002, 2):
        assert q_eu[n] > 5 * q_od[n], f"Odd failure at n={n}"
    print("  [OK] Odd n: fails for ALL odd 1 <= n <= 59, holds for ALL odd 61 <= n <= 5001")

    print("\n--- Small Even Values (n = 2..16, plus milestones) ---")
    for n in [2, 4, 6, 8, 10, 12, 14, 16, 20, 50, 100, 400, 1000, 4000]:
        m = n // 2
        print(f"  n={n:4d} (m={m:4d}): q_eu={q_eu[n]}, q_od={q_od[n]}, p(m)={ev_only[n]}, p(m)-4*q_od={ev_only[n]-4*q_od[n]}, q_eu/q_od={q_eu[n]/q_od[n] if q_od[n] else float('inf'):.3f}")

    print("\n--- Odd Boundary Values (n = 51..67, plus milestones) ---")
    for n in [51, 53, 55, 57, 59, 61, 63, 65, 67, 101, 401, 1001, 4801]:
        print(f"  n={n:4d}: q_eu={q_eu[n]}, q_od={q_od[n]}, 5*q_od={5*q_od[n]}, q_eu-5*q_od={q_eu[n]-5*q_od[n]}, q_eu/q_od={q_eu[n]/q_od[n]:.4f}")

    print("\nALL CHECKS PASSED SUCCESSFULLY!")


if __name__ == "__main__":
    verify_small_brute_force()
    verify_exact_tail_bounds()
    verify_finite_dp()
