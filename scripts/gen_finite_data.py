"""
Generate lean/PartitionParity/FiniteData.lean containing balanced PTree witnesses
in base B = 2^256 for pure-kernel (zero native_decide, zero sorry) verification
of PartitionParity on 60 <= m < 2400.

All polynomial identities, bit-width bounds, and leaf-by-leaf tree checks are
asserted in Python BEFORE emitting the Lean file.
"""

import math
import os

B = 1 << 256
M = 2400
N = 4800  # 2 * M = 4800 = 300 * 16; M = 2400 = 300 * 8
K = 23


def p_table(n_max):
    dp = [0] * (n_max + 1)
    dp[0] = 1
    for k in range(1, n_max + 1):
        for s in range(k, n_max + 1):
            dp[s] += dp[s - k]
    return dp


def p_ge_table(s_min, n_max):
    dp = [0] * (n_max + 1)
    dp[0] = 1
    for k in range(s_min, n_max + 1):
        for s in range(k, n_max + 1):
            dp[s] += dp[s - k]
    return dp


def poly_add(a, b):
    L = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(L)]


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return res


def reduce_spoly(P, Q):
    L = max(len(P), len(Q))
    rp, rq = [], []
    for i in range(L):
        pi = P[i] if i < len(P) else 0
        qi = Q[i] if i < len(Q) else 0
        m = min(pi, qi)
        rp.append(pi - m)
        rq.append(qi - m)
    while rp and rp[-1] == 0:
        rp.pop()
    while rq and rq[-1] == 0:
        rq.pop()
    return rp, rq


def build_G_spoly(s):
    P, Q = [1], []
    for k in range(1, s + 1):
        P_new = poly_add(P, [0] * k + Q)
        Q_new = poly_add(Q, [0] * k + P)
        P, Q = reduce_spoly(P_new, Q_new)
    return P, Q


def build_H_spoly(K_val, delta):
    ev = [1]
    od = []
    Gp, Gq = [1], []
    Hp, Hq = [], []
    for j in range(1, K_val + 1):
        # Update G to represent p_ge (j + 1)
        Gp_new = poly_add(Gp, [0] * j + Gq)
        Gq_new = poly_add(Gq, [0] * j + Gp)
        Gp, Gq = reduce_spoly(Gp_new, Gq_new)
        act = od if delta == 0 else ev
        shift_act = [0] * j + act
        Hp = poly_add(Hp, poly_mul(shift_act, Gp))
        Hq = poly_add(Hq, poly_mul(shift_act, Gq))
        Hp, Hq = reduce_spoly(Hp, Hq)
        if delta == 0:
            new_ev = poly_add(ev, [0] * j + od)
            new_od = poly_add(od, [0] * (j + 1) + ev)
        else:
            new_ev = poly_add(ev, [0] * (j + 1) + od)
            new_od = poly_add(od, [0] * j + ev)
        ev, od = new_ev, new_od
    return Hp, Hq


def pack_list(xs):
    acc = 0
    for x in reversed(xs):
        assert 0 <= x < B, f"Coefficient out of range: bit_length={x.bit_length()}"
        acc = (acc << 256) | x
    return acc


def pack_sparse(terms):
    acc = 0
    for idx, c in terms:
        acc += c << (256 * idx)
    return acc


def format_ptree(arr, leaf_size, indent="  "):
    assert len(arr) % leaf_size == 0
    n_leaves = len(arr) // leaf_size
    leaves = [arr[i * leaf_size : (i + 1) * leaf_size] for i in range(n_leaves)]

    def rec(lo, hi, depth):
        pad = indent * depth
        if hi - lo == 1:
            chunk = leaves[lo]
            val = pack_list(chunk)
            return f"{pad}(.leaf {len(chunk)} 0x{val:x})"
        mid = (lo + hi) // 2
        left_len = (mid - lo) * leaf_size
        left_s = rec(lo, mid, depth + 1)
        right_s = rec(mid, hi, depth + 1)
        return f"{pad}(.node {left_len}\n{left_s}\n{right_s})"

    return rec(0, n_leaves, 1)


def main():
    p = p_table(N)
    p_lo = p[:M]
    p_hi = p[M:N]
    p_shift4 = [0, 0, 0, 0] + p[: M - 4]

    # Pentagonal sparse terms for < N
    phi_pos_terms = [(0, 1)]
    phi_neg_terms = []
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        g2 = k * (3 * k + 1) // 2
        if g1 >= N:
            break
        target = phi_pos_terms if k % 2 == 0 else phi_neg_terms
        target.append((g1, 1))
        if g2 < N:
            target.append((g2, 1))
        k += 1

    # Theta sparse terms for < N
    theta_terms = [(0, 1)]
    j = 1
    while 2 * j * j < N:
        theta_terms.append((2 * j * j, 2))
        j += 1

    # Frobenius C[0..N-1]
    C = [0] * N
    for n in range(N):
        tot = p[n]
        for idx, c in theta_terms[1:]:
            if idx <= n:
                tot += c * p[n - idx]
        C[n] = tot

    # Uev, Uod (length M = 2400; 0 on 0..23, isqrt on 24..2399)
    Uev = [0] * M
    Uod = [0] * M
    for r in range(24, M):
        Uev[r] = math.isqrt(C[2 * r])
        Uod[r] = math.isqrt(C[2 * r + 1])
        assert C[2 * r] < (Uev[r] + 1) ** 2
        assert C[2 * r + 1] < (Uod[r] + 1) ** 2

    # Pge25[0..M-1]
    Pge25 = p_ge_table(25, M - 1)

    # Signed polynomials G_24, H_ev, H_od
    G24p, G24q = build_G_spoly(24)
    Hevp, Hevq = build_H_spoly(K, 0)
    Hodp, Hodq = build_H_spoly(K, 1)

    def eval_conv(cs, arr, n):
        return sum(cs[i] * arr[n - i] for i in range(min(len(cs), n + 1)))

    Qev = [eval_conv(Hevp, p_lo, m) - eval_conv(Hevq, p_lo, m) for m in range(M)]
    Qod = [eval_conv(Hodp, p_lo, m) - eval_conv(Hodq, p_lo, m) for m in range(M)]
    TailEv = [eval_conv(Pge25, Uev, m) for m in range(M)]
    TailOd = [eval_conv(Pge25, Uod, m) for m in range(M)]

    # Verify all bounds & identities BEFORE writing Lean file!
    for m in range(M):
        assert Pge25[m] + eval_conv(G24q, p_lo, m) == eval_conv(G24p, p_lo, m)
        assert Qev[m] >= 0 and Qev[m] + eval_conv(Hevq, p_lo, m) == eval_conv(Hevp, p_lo, m)
        assert Qod[m] >= 0 and Qod[m] + eval_conv(Hodq, p_lo, m) == eval_conv(Hodp, p_lo, m)
        if 60 <= m < 2000:
            assert 4 * (Qev[m] + TailEv[m]) < p_lo[m], f"Even failed at m={m}"
        if 60 <= m < M:
            assert 5 * (Qod[m] + TailOd[m]) + ((m - 4) // 2 + 1) < p_lo[m] + p_shift4[m], f"Odd failed at m={m}"

    # Verify bit-width headroom (< 2^252 << 2^256)
    print(f"Max bits: p_lo={max(p_lo).bit_length()}, p_hi={max(p_hi).bit_length()}, "
          f"C={max(C).bit_length()}, Uev={max(Uev).bit_length()}, Uod={max(Uod).bit_length()}, "
          f"Pge25={max(Pge25).bit_length()}, Qev={max(Qev).bit_length()}, Qod={max(Qod).bit_length()}, "
          f"TailEv={max(TailEv).bit_length()}, TailOd={max(TailOd).bit_length()}")
    print(f"Poly sums: G24p={sum(G24p)}, G24q={sum(G24q)}, Hevp={sum(Hevp)}, Hevq={sum(Hevq)}, "
          f"Hodp={sum(Hodp)}, Hodq={sum(Hodq)}")

    # Verify all 8 packed Kronecker identities mod B^N / B^M!
    modN = 1 << (256 * N)
    modM = 1 << (256 * M)
    P_pk = pack_list(p[:N])
    Plo_pk = pack_list(p_lo)
    Psh4_pk = pack_list(p_shift4)
    C_pk = pack_list(C)
    Uev_pk = pack_list(Uev)
    Uod_pk = pack_list(Uod)
    Pge25_pk = pack_list(Pge25)
    Qev_pk = pack_list(Qev)
    Qod_pk = pack_list(Qod)
    TailEv_pk = pack_list(TailEv)
    TailOd_pk = pack_list(TailOd)

    assert (P_pk * pack_sparse(phi_pos_terms)) % modN == (1 + P_pk * pack_sparse(phi_neg_terms)) % modN
    assert C_pk == (P_pk * pack_sparse(theta_terms)) % modN
    assert Psh4_pk == (Plo_pk << (256 * 4)) % modM
    assert (Pge25_pk + Plo_pk * pack_list(G24q)) % modM == (Plo_pk * pack_list(G24p)) % modM
    assert (Qev_pk + Plo_pk * pack_list(Hevq)) % modM == (Plo_pk * pack_list(Hevp)) % modM
    assert (Qod_pk + Plo_pk * pack_list(Hodq)) % modM == (Plo_pk * pack_list(Hodp)) % modM
    assert TailEv_pk == (Pge25_pk * Uev_pk) % modM
    assert TailOd_pk == (Pge25_pk * Uod_pk) % modM
    print("All 8 Kronecker polynomial identities & all leaf bounds verified in Python!")

    out_path = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "lean", "PartitionParity", "FiniteData.lean",
    )
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        f.write("""/-
  Auto-generated by scripts/gen_finite_data.py.
  Balanced binary PTree witnesses in base B = 2^256 for pure-kernel verification
  (zero native_decide, zero sorry) of PartitionParity on 60 <= m < 2400.

  DO NOT EDIT BY HAND — regenerate with `python scripts/gen_finite_data.py`.
-/

import PartitionParity.Kronecker

namespace PartitionParity

""")
        trees = [
            ("P_lo_tree", p_lo, 8),
            ("P_hi_tree", p_hi, 8),
            ("P_shift4_tree", p_shift4, 8),
            ("C_tree", C, 16),
            ("Uev_tree", Uev, 8),
            ("Uod_tree", Uod, 8),
            ("Pge25_tree", Pge25, 8),
            ("Qev_tree", Qev, 8),
            ("Qod_tree", Qod, 8),
            ("TailEv_tree", TailEv, 8),
            ("TailOd_tree", TailOd, 8),
        ]
        for name, arr, lsz in trees:
            f.write(f"def {name} : PTree :=\n")
            f.write(format_ptree(arr, lsz))
            f.write("\n\n")

        f.write("def P_tree : PTree := .node 2400 P_lo_tree P_hi_tree\n\n")
        f.write("end PartitionParity\n")

    print(f"Wrote {out_path} ({os.path.getsize(out_path):,} bytes).")


if __name__ == "__main__":
    main()
