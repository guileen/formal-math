#!/usr/bin/env python3
"""
Task B (C86D9-20261214-02): Quaternary Codes A_4(n, d) over F_4^n = (Z_2^2)^n
Integer Projection (both F_4-subspaces of order 4^t and general F_2-subgroups of order 2^m)
+ Odd-M Parity Norm Floor (2 !| M => |S_a|^2 >= 1 => Y_k >= 3^k * C(n,k))
+ Shortening Capacity Inequalities + C99 Pricer + Exact Rational Farkas Certificates.

Step 1: Exact enumeration verification on n = 3 of:
  - Quaternary Krawtchouk identity K_k^(4)(i)
  - Odd-M character sum parity norm lower bound Y_k >= 3^k * C(n, k)
  - Cell integrality for ALL F_4-subspaces (order 4^t) AND F_2-subgroups (order 2^m)
Step 2: Sweep Brouwer quaternary table n in [6, 12], d in {3, 4, 5} with cascading U_s,
  residue-aware search, ablation, and 100% independent Fraction blind verification.
"""
import concurrent.futures
import ctypes
import json
import math
import os
import random
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

os.environ["CUDA_VISIBLE_DEVICES"] = ""

_LIB_PATH = Path("/workspace/llmwork/bpcp-codes-202612/c_pricer/libquaternary_pricer.so")
_LIB = ctypes.CDLL(str(_LIB_PATH))
_LIB.price_f4_subgroup.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_double),
    ctypes.POINTER(ctypes.c_int),
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint32),
]
_LIB.price_f4_subgroup.restype = ctypes.c_double


# Brouwer published quaternary upper bounds table A_4(n, d) (aeb.win.tue.nl/codes/quaternary-1.html)
BROUWER_Q4_UB = {
    # d = 3
    (3, 3): 4, (4, 3): 16, (5, 3): 64, (6, 3): 176, (7, 3): 596,
    (8, 3): 2340, (9, 3): 9344, (10, 3): 30427, (11, 3): 109226, (12, 3): 419430,
    # d = 4
    (4, 4): 4, (5, 4): 16, (6, 4): 64, (7, 4): 155, (8, 4): 596,
    (9, 4): 2314, (10, 4): 8951, (11, 4): 30427, (12, 4): 109226,
    # d = 5
    (5, 5): 4, (6, 5): 9, (7, 5): 32, (8, 5): 128, (9, 5): 512,
    (10, 5): 2045, (11, 5): 6241, (12, 5): 20852,
}

BROUWER_Q4_LB = {
    # d = 3
    (6, 3): 164, (7, 3): 512, (8, 3): 2048, (9, 3): 8192, (10, 3): 24576, (11, 3): 77056, (12, 3): 262144,
    # d = 4
    (6, 4): 64, (7, 4): 128, (8, 4): 352, (9, 4): 1152, (10, 4): 4192, (11, 4): 16384, (12, 4): 65536,
    # d = 5
    (6, 5): 9, (7, 5): 32, (8, 5): 76, (9, 5): 256, (10, 5): 1024, (11, 5): 4096, (12, 5): 8192,
}


def krawtchouk_quaternary(n: int, k: int, i: int) -> int:
    total = 0
    for j in range(min(k, i) + 1):
        if k - j <= n - i:
            sign = -1 if (j % 2 == 1) else 1
            total += sign * (3 ** (k - j)) * math.comb(i, j) * math.comb(n - i, k - j)
    return total


def rho_pow2(m: int, M: int) -> int:
    """Cell integrality floor for subgroup of order 2^m: r * (2^m - r), r = M mod 2^m.
    Note: for m = 2t, 2^m = 4^t, so rho_pow2(2t, M) == rho_t^(4)(M)."""
    q = 1 << m
    r = M % q
    return r * (q - r)


def capacity_rhs_4(s: int, M: int, U_s: int) -> int:
    if M > (4 ** s) * U_s:
        return -1
    Q, R = divmod(M, U_s)
    return (4 ** s) * (Q * U_s * U_s + R * R) - M * M


def weight_f4_int(v: int) -> int:
    nz = (v | (v >> 1)) & 0x55555555
    return nz.bit_count()


def vec_to_packed(vec: list[int]) -> int:
    v = 0
    for j, x in enumerate(vec):
        v |= (int(x) & 3) << (2 * j)
    return v


def packed_to_vec(v: int, n: int) -> list[int]:
    return [(v >> (2 * j)) & 3 for j in range(n)]


def span_and_omega_f4_packed(basis: list[int]) -> tuple[int, dict[int, int]]:
    """Exact F_2-span size (under XOR) and Hamming weight enumerator in (Z_2^2)^n."""
    span = [0]
    for b in basis:
        span.extend([u ^ b for u in span])
    uniq = set(span)
    omega = {}
    for u in uniq:
        if u != 0:
            w = weight_f4_int(u)
            omega[w] = omega.get(w, 0) + 1
    return len(uniq), omega


def f4_mul(a: int, b: int) -> int:
    """Multiplication in F_4 = {0, 1, 2=w, 3=w^2} with w^2 = w + 1."""
    table = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    return table[a][b]


def f4_basis_to_f2_packed(f4_rows: list[list[int]]) -> list[int]:
    """Convert an F_4-basis of dim t into an F_2-basis of dim 2t (v and w*v for each row)."""
    packed = []
    for row in f4_rows:
        packed.append(vec_to_packed(row))
        packed.append(vec_to_packed([f4_mul(2, x) for x in row]))
    return packed


def verify_small_n3() -> dict:
    """
    Exact enumeration verification on n = 3 (G = (Z_2^2)^3, |G| = 64):
      1. Quaternary Krawtchouk identity sum_{wt(a)=k} chi_a(x) == K_k^(4)(wt(x)) for ALL x, k.
      2. Odd-M parity norm floor Y_k >= 3^k * C(n, k) and even-M vanishing check.
      3. Both F_4-subspaces (order 4^t) and F_2-subgroups (order 2^m) dual & primal cell integrality.
    """
    n = 3
    all_vecs = list(range(64))
    wt = [weight_f4_int(v) for v in all_vecs]

    # 1. Exact Krawtchouk identity check for all 64 vectors x and k in 0..3
    kraw_checks = 0
    for x in all_vecs:
        i = wt[x]
        for k in range(n + 1):
            lhs = sum(1 if ((a & x).bit_count() % 2 == 0) else -1 for a in all_vecs if wt[a] == k)
            rhs = krawtchouk_quaternary(n, k, i)
            assert lhs == rhs, f"Krawtchouk mismatch x={x}, k={k}: {lhs} != {rhs}"
            kraw_checks += 1

    # Build representative F_2-subgroups of orders 2^1..2^5 (including F_4-subspaces of orders 4, 16)
    test_subgroups = [
        ("f2_dim1_w1", 1, [vec_to_packed([1, 0, 0])]),
        ("f2_dim1_w3", 1, [vec_to_packed([1, 2, 3])]),
        ("f4_dim1_coord", 2, f4_basis_to_f2_packed([[1, 0, 0]])),
        ("f4_dim1_diag", 2, f4_basis_to_f2_packed([[1, 1, 1]])),
        ("f2_dim3_mixed", 3, [vec_to_packed([1, 0, 0]), vec_to_packed([2, 0, 0]), vec_to_packed([0, 1, 1])]),
        ("f4_dim2_zerosum", 4, f4_basis_to_f2_packed([[1, 1, 0], [1, 0, 1]])),
        ("f2_dim5_hyper", 5, [
            vec_to_packed([1, 0, 0]), vec_to_packed([2, 0, 0]),
            vec_to_packed([0, 1, 0]), vec_to_packed([0, 2, 0]),
            vec_to_packed([0, 0, 1]),
        ]),
    ]
    sub_data = []
    for name, m, basis in test_subgroups:
        sz, om = span_and_omega_f4_packed(basis)
        assert sz == (1 << m)
        sub_data.append((name, m, basis, om))

    # 2 & 3. Test 200 codes across M = 1..16 (including all extremal & random subsets)
    rng = random.Random(20261214)
    denom_k = {k: (3 ** k) * math.comb(n, k) for k in range(n + 1)}
    odd_M_tested = 0
    even_M_zero_hit = False
    dual_checks = 0
    primal_checks = 0

    for M in range(1, 17):
        for trial in range(15):
            if trial == 0:
                C = all_vecs[:M]
            elif trial == 1:
                C = [v for v in all_vecs if (v & 3) in (0, 1)][:M] if M <= 32 else rng.sample(all_vecs, M)
            else:
                C = rng.sample(all_vecs, M)

            # Compute exact S_a and Y_k
            Y = {k: 0 for k in range(1, n + 1)}
            for a in range(1, 64):
                S_a = sum(1 if ((a & c).bit_count() % 2 == 0) else -1 for c in C)
                assert (S_a - M) % 2 == 0
                if M % 2 == 1:
                    assert S_a * S_a >= 1
                else:
                    if S_a == 0:
                        even_M_zero_hit = True
                Y[wt[a]] += S_a * S_a

            if M % 2 == 1:
                odd_M_tested += 1
                for k in range(1, n + 1):
                    assert Y[k] >= denom_k[k]

            # Distance distribution x_j = (1/M) * |{(c1,c2) in C^2 : wt(c1^c2) == j}|
            dist_cnt = {j: 0 for j in range(n + 1)}
            for c1 in C:
                for c2 in C:
                    dist_cnt[wt[c1 ^ c2]] += 1

            # Check every subgroup dual & primal integrality inequality
            for name, m, basis, om in sub_data:
                lhs_dual = sum(Fraction(cnt, denom_k[k]) * Y[k] for k, cnt in om.items())
                rhs_dual = Fraction(rho_pow2(m, M))
                assert lhs_dual >= rhs_dual, f"Dual integrality failed {name}, M={M}: {lhs_dual} < {rhs_dual}"
                dual_checks += 1

                # Primal check: V = subgroup of order 2^m => dual order 2^(2n-m)
                m_dual = 2 * n - m
                lhs_primal = Fraction(1 << m_dual) * sum(
                    Fraction(om.get(j, 0), denom_k[j]) * dist_cnt[j] for j in range(1, n + 1)
                ) + Fraction((1 << m_dual) * M)
                rhs_primal = Fraction(M * M + rho_pow2(m_dual, M))
                assert lhs_primal >= rhs_primal, f"Primal integrality failed {name}, M={M}: {lhs_primal} < {rhs_primal}"
                primal_checks += 1

    return {
        "n": n,
        "krawtchouk_identities_verified": kraw_checks,
        "odd_M_codes_verified": odd_M_tested,
        "even_M_zero_Sa_observed": even_M_zero_hit,
        "dual_subgroup_ineq_verified": dual_checks,
        "primal_subgroup_ineq_verified": primal_checks,
        "status": "PASS",
    }


def classic_delsarte_quaternary(n: int, d: int) -> float:
    vi = list(range(d, n + 1))
    A_ub = [[-float(krawtchouk_quaternary(n, k, i)) for i in vi] for k in range(1, n + 1)]
    b_ub = [float(krawtchouk_quaternary(n, k, 0)) for k in range(1, n + 1)]
    res = linprog([-1.0] * len(vi), A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)] * len(vi), method="highs")
    assert res.success
    return 1.0 - float(res.fun)


def structured_quaternary_subgroups(n: int) -> list[tuple[str, int, list[int]]]:
    """Structured F_4-subspaces and F_2-subgroups of (Z_2^2)^n."""
    subs = []

    # 1. Coordinate F_2-subgroups for ALL m = 1..2n-1 (both full F_4 coords and half-coords!)
    for m in range(1, 2 * n):
        basis = []
        full = m // 2
        rem = m % 2
        for j in range(full):
            basis.append(1 << (2 * j))
            basis.append(2 << (2 * j))
        if rem:
            basis.append(1 << (2 * full))
        subs.append((f"coord_m{m}", m, basis))

    # 2. Zero-sum F_4-subspaces (dim 2t on t+1 coords) and F_2 single-plane zero-sum (dim t on t+1 coords)
    for t in range(1, min(6, n)):
        f4_rows = []
        f2_basis = []
        for j in range(1, t + 1):
            row = [0] * n
            row[0] = 1
            row[j] = 1
            f4_rows.append(row)
            f2_basis.append(vec_to_packed(row))
        subs.append((f"zerosum_f4_t{t}", 2 * t, f4_basis_to_f2_packed(f4_rows)))
        subs.append((f"zerosum_f2_m{t}", t, f2_basis))

    # 3. Quaternary simplex [5, 2, 4]_4 and replications
    g5 = [[1, 0, 1, 1, 1], [0, 1, 1, 2, 3]]
    for rep in range(1, (n // 5) + 1):
        r0 = g5[0] * rep + [0] * (n - 5 * rep)
        r1 = g5[1] * rep + [0] * (n - 5 * rep)
        subs.append((f"simplex5_rep{rep}_f4", 4, f4_basis_to_f2_packed([r0, r1])))
    if n >= 10:
        b = f4_basis_to_f2_packed([
            g5[0] + [0] * (n - 5), g5[1] + [0] * (n - 5),
            [0] * 5 + g5[0] + [0] * (n - 10), [0] * 5 + g5[1] + [0] * (n - 10),
        ])
        subs.append(("simplex5_sum2_m8", 8, b))

    # 4. Hexacode [6, 3, 4]_4 (famous self-dual F_4 code: wt dist 1 + 45 z^4 + 18 z^6!)
    if n >= 6:
        hex_rows = [
            [1, 0, 0, 1, 2, 2] + [0] * (n - 6),
            [0, 1, 0, 2, 1, 2] + [0] * (n - 6),
            [0, 0, 1, 2, 2, 1] + [0] * (n - 6),
        ]
        subs.append(("hexacode6_m6", 6, f4_basis_to_f2_packed(hex_rows)))
        subs.append(("hexacode6_sub_m4", 4, f4_basis_to_f2_packed(hex_rows[:2])))
        if n >= 12:
            hex_rep = [
                [1, 0, 0, 1, 2, 2] * 2 + [0] * (n - 12),
                [0, 1, 0, 2, 1, 2] * 2 + [0] * (n - 12),
                [0, 0, 1, 2, 2, 1] * 2 + [0] * (n - 12),
            ]
            subs.append(("hexacode6_rep2_m6", 6, f4_basis_to_f2_packed(hex_rep)))

    # 5. Binary Hamming [7,4,3]_2, extended Hamming [8,4,4]_2, Simplex [7,3,4]_2 embedded in bit-plane 0
    if n >= 7:
        h7 = [
            [1, 0, 0, 0, 1, 1, 0] + [0] * (n - 7),
            [0, 1, 0, 0, 1, 0, 1] + [0] * (n - 7),
            [0, 0, 1, 0, 0, 1, 1] + [0] * (n - 7),
            [0, 0, 0, 1, 1, 1, 1] + [0] * (n - 7),
        ]
        subs.append(("bin_ham7_m4", 4, [vec_to_packed(r) for r in h7]))
        subs.append(("bin_ham7_f4_m8", 8, f4_basis_to_f2_packed(h7)))
        s7 = [
            [1, 0, 1, 0, 1, 0, 1] + [0] * (n - 7),
            [0, 1, 1, 0, 0, 1, 1] + [0] * (n - 7),
            [0, 0, 0, 1, 1, 1, 1] + [0] * (n - 7),
        ]
        subs.append(("bin_simp7_m3", 3, [vec_to_packed(r) for r in s7]))
        subs.append(("bin_simp7_f4_m6", 6, f4_basis_to_f2_packed(s7)))
    if n >= 8:
        eh8 = [
            [1, 0, 0, 0, 1, 1, 0, 1] + [0] * (n - 8),
            [0, 1, 0, 0, 1, 0, 1, 1] + [0] * (n - 8),
            [0, 0, 1, 0, 0, 1, 1, 1] + [0] * (n - 8),
            [0, 0, 0, 1, 1, 1, 1, 0] + [0] * (n - 8),
        ]
        subs.append(("bin_eham8_m4", 4, [vec_to_packed(r) for r in eh8]))
        subs.append(("bin_eham8_f4_m8", 8, f4_basis_to_f2_packed(eh8)))

    # 6. Quaternary [11, 5, 6]_4 / [12, 6, 6]_4 dodecacode-like cyclic/bordered QR construction
    if n >= 12:
        # Bordered circulant over F_4 (QR mod 5 -> [12, 6, 6]_4 additive or linear):
        # Classic [12, 6, 6]_4 quadratic residue code over F_4 (actually [12,6,6]_4 Hermitian self-dual):
        # P = bordered circulant with 0 on diag, 1 on border, {2,3} pattern
        circ = [0, 1, 2, 3, 3, 2] # length 6? No, mod 5 border:
        # Use [I_6 | P] where P_0 = [0,1,1,1,1,1], P_r = [1] + circ([0,2,3,3,2])
        qr5 = [0, 2, 3, 3, 2]
        P = [[0, 1, 1, 1, 1, 1]]
        for r in range(5):
            P.append([1] + [qr5[(c - r) % 5] for c in range(5)])
        rows12 = []
        for r in range(6):
            row = [0] * n
            row[r] = 1
            for c in range(6):
                row[6 + c] = P[r][c]
            rows12.append(row)
        subs.append(("q4_12_sub_m8", 8, f4_basis_to_f2_packed(rows12[:4])))
        subs.append(("q4_12_sub_m10", 10, f4_basis_to_f2_packed(rows12[:5])))

    # 7. Disjoint blocks of weights 2, 3, 4
    for w in (2, 3, 4):
        for t in range(1, min(6, n // w + 1)):
            f4_rows = []
            f2_rows = []
            for j in range(t):
                row = [0] * n
                for k in range(w):
                    row[j * w + k] = 1
                f4_rows.append(row)
                f2_rows.append(vec_to_packed(row))
            if 2 * t <= 10:
                subs.append((f"block_w{w}_f4_t{t}", 2 * t, f4_basis_to_f2_packed(f4_rows)))
            subs.append((f"block_w{w}_f2_m{t}", t, f2_rows))

    return subs


def call_c_pricer_f4(n: int, dim_f2: int, cost_dict: dict[int, float], good_weights: list[int],
                     n_trials: int, n_cand: int, seed: int) -> tuple[float, list[int]]:
    cost_arr = (ctypes.c_double * (n + 1))()
    cost_arr[0] = 0.0
    for k in range(1, n + 1):
        cost_arr[k] = float(cost_dict.get(k, 0.0))
    gw_arr = (ctypes.c_int * max(1, len(good_weights)))()
    for i, w in enumerate(good_weights):
        gw_arr[i] = int(w)
    out_basis = (ctypes.c_uint32 * dim_f2)()
    val = _LIB.price_f4_subgroup(
        n, dim_f2, cost_arr, gw_arr, len(good_weights), n_trials, n_cand, seed, out_basis
    )
    if val >= 1e299:
        return val, []
    return float(val), [int(out_basis[r]) for r in range(dim_f2)]


def solve_and_certify_quaternary(
    n: int,
    d: int,
    M: int,
    U_table: dict[int, int],
    use_odd_floor: bool = True,
    use_capacity: bool = True,
    use_subgroups: bool = True,
    max_rounds: int = 12,
    time_limit_s: float = 6.0,
    struct_cache=None,
):
    t0 = time.time()
    var_indices = list(range(d, n + 1))
    K = {k: {i: krawtchouk_quaternary(n, k, i) for i in [0] + var_indices} for k in range(n + 1)}
    denom_k = {k: (3 ** k) * math.comb(n, k) for k in range(n + 1)}

    cuts = []

    def add_raw_cut(name, row, rhs, ctype, coeffs_k, bound, meta):
        cuts.append({
            "name": name, "type": ctype, "coeffs_k": coeffs_k, "bound": bound,
            "row": row, "rhs": rhs, "meta": meta
        })

    def add_Y_lower(name: str, coeffs_k: dict[int, Fraction], lb: Fraction, meta: dict):
        const_term = sum(ck * M * K[k][0] for k, ck in coeffs_k.items())
        row = [-sum(ck * M * K[k][i] for k, ck in coeffs_k.items()) for i in var_indices]
        rhs = const_term - lb
        add_raw_cut(name, row, rhs, "lower", coeffs_k, lb, meta)

    def add_Y_upper(name: str, coeffs_k: dict[int, Fraction], ub: Fraction, meta: dict):
        const_term = sum(ck * M * K[k][0] for k, ck in coeffs_k.items())
        row = [sum(ck * M * K[k][i] for k, ck in coeffs_k.items()) for i in var_indices]
        rhs = ub - const_term
        add_raw_cut(name, row, rhs, "upper", coeffs_k, ub, meta)

    def add_primal_integrality(name: str, m_dual: int, basis_V: list[int], omega_V: dict[int, int]):
        rho = rho_pow2(m_dual, M)
        scale = (1 << m_dual) * M
        row = [-Fraction(scale * omega_V.get(j, 0), denom_k[j]) for j in var_indices]
        rhs = Fraction(scale - (M * M + rho))
        add_raw_cut(name, row, rhs, "primal_integrality", None, Fraction(rho), {
            "family": "primal_integrality", "m_dual": m_dual, "r_f2": 2 * n - m_dual,
            "basis_V_packed": basis_V, "omega_V": omega_V
        })

    # 1. Delsarte + Odd-M Parity Norm Floor (2 !| M => |S_a|^2 >= 1 => Y_k >= 3^k * C(n, k))
    for k in range(1, n + 1):
        lb = Fraction(denom_k[k]) if (use_odd_floor and (M % 2 == 1)) else Fraction(0)
        add_Y_lower(f"delsarte_k{k}", {k: Fraction(1)}, lb,
                    {"family": "delsarte", "k": k, "odd_parity_floor": (use_odd_floor and (M % 2 == 1))})

    # 2. Quaternary shortening capacity inequalities
    if use_capacity:
        for s, U_s in sorted(U_table.items()):
            if s >= n:
                continue
            ub = capacity_rhs_4(s, M, U_s)
            if ub < 0:
                return True, {
                    "scheme": "quaternary_hamming", "n": n, "d": d, "M": M,
                    "trivial_capacity": True, "s": s, "U_s": U_s
                }, {"elapsed": time.time() - t0, "round": -1}
            coeffs_k = {k: Fraction(math.comb(s, k), math.comb(n, k)) for k in range(1, s + 1)}
            add_Y_upper(f"cap_s{s}_U{U_s}", coeffs_k, Fraction(ub), {"family": "capacity", "s": s, "U_s": U_s})

    # 3. Structured subgroups (dual and primal)
    seen_dual = set()
    seen_primal = set()
    if use_subgroups:
        if struct_cache is None:
            struct_list = []
            for sname, m, basis in structured_quaternary_subgroups(n):
                if m > 10:
                    continue
                sz, om = span_and_omega_f4_packed(basis)
                if sz == (1 << m):
                    struct_list.append((sname, m, basis, om))
        else:
            struct_list = struct_cache

        for sname, m, basis, om in struct_list:
            rho = rho_pow2(m, M)
            if rho > 0:
                key = (m, tuple(sorted(om.items())))
                if key not in seen_dual:
                    seen_dual.add(key)
                    coeffs_k = {k: Fraction(cnt, denom_k[k]) for k, cnt in om.items()}
                    add_Y_lower(f"struct_{sname}", coeffs_k, Fraction(rho),
                                {"family": "integrality", "m_f2": m, "basis_packed": basis, "omega": om})
            m_dual = 2 * n - m
            if m_dual >= 1:
                rho_d = rho_pow2(m_dual, M)
                if rho_d > 0:
                    pkey = (m, tuple(sorted(om.items())))
                    if pkey not in seen_primal:
                        seen_primal.add(pkey)
                        add_primal_integrality(f"struct_primal_{sname}", m_dual, basis, om)

        # Also add all coordinate primal cuts for m_dual = 1..2n-1 (even when r_f2 > 10)
        for m_dual in range(1, 2 * n):
            rho_d = rho_pow2(m_dual, M)
            if rho_d == 0:
                continue
            r_f2 = 2 * n - m_dual
            full = r_f2 // 2
            rem = r_f2 % 2
            # Exact weight enumerator of coordinate subgroup on `full` full coords + `rem` half-coord
            om_V = {}
            for j in range(1, full + rem + 1):
                cnt = (3 ** j) * math.comb(full, j)
                if rem:
                    cnt += (3 ** (j - 1)) * math.comb(full, j - 1)
                if cnt > 0:
                    om_V[j] = cnt
            pkey = (r_f2, tuple(sorted(om_V.items())))
            if pkey not in seen_primal:
                seen_primal.add(pkey)
                basis_V = []
                for j in range(full):
                    basis_V.append(1 << (2 * j))
                    basis_V.append(2 << (2 * j))
                if rem:
                    basis_V.append(1 << (2 * full))
                add_primal_integrality(f"coord_primal_m{m_dual}", m_dual, basis_V, om_V)

    m_vars = len(var_indices)
    z_opt = 0.0
    rnd = 0
    for rnd in range(max_rounds):
        n_cuts = len(cuts)
        A_ub = np.zeros((n_cuts, m_vars + 1), dtype=np.float64)
        b_ub = np.zeros(n_cuts, dtype=np.float64)
        scales = np.ones(n_cuts, dtype=np.float64)
        for j, c in enumerate(cuts):
            r_f = np.array([float(v) for v in c["row"]], dtype=np.float64)
            rhs_f = float(c["rhs"])
            sc = max(1.0, float(np.max(np.abs(r_f))), abs(rhs_f))
            scales[j] = sc
            A_ub[j, :m_vars] = r_f / sc
            A_ub[j, m_vars] = -1.0
            b_ub[j] = rhs_f / sc

        A_eq = np.zeros((1, m_vars + 1), dtype=np.float64)
        A_eq[0, :m_vars] = 1.0
        c_obj = np.zeros(m_vars + 1, dtype=np.float64)
        c_obj[m_vars] = 1.0

        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[float(M - 1)],
                      bounds=[(0.0, None)] * (m_vars + 1), method="highs",
                      options={"primal_feasibility_tolerance": 1e-10,
                               "dual_feasibility_tolerance": 1e-10})
        if not res.success:
            return False, None, {"error": res.message, "round": rnd}

        z_opt = float(res.fun)
        if z_opt > 1e-9:
            u_float = np.maximum(-res.ineqlin.marginals / scales, 0.0)
            u_max = float(np.max(u_float)) if len(u_float) > 0 else 0.0
            if u_max > 0.0:
                u_norm = u_float / u_max
                for max_denom in [10**3, 10**5, 10**7, 10**10, 10**13, None]:
                    if max_denom is not None:
                        u_frac = [Fraction(float(u)).limit_denominator(max_denom) if u > 1e-16 else Fraction(0)
                                  for u in u_norm]
                    else:
                        u_frac = [Fraction(float(u)) if u > 0.0 else Fraction(0) for u in u_norm]
                    u_frac = [max(Fraction(0), u) for u in u_frac]
                    col_sums = []
                    for idx in range(m_vars):
                        s_val = Fraction(0)
                        for j, u in enumerate(u_frac):
                            if u != 0:
                                s_val += u * cuts[j]["row"][idx]
                        col_sums.append(s_val)
                    v_frac = -min(col_sums)
                    rhs_sum = sum(u * cuts[j]["rhs"] for j, u in enumerate(u_frac) if u != 0)
                    farkas_val = rhs_sum + v_frac * (M - 1)
                    if farkas_val < 0:
                        active_terms = []
                        for j, u in enumerate(u_frac):
                            if u > 0:
                                c = cuts[j]
                                active_terms.append({
                                    "name": c["name"],
                                    "type": c["type"],
                                    "multiplier": [u.numerator, u.denominator],
                                    "bound": [c["bound"].numerator, c["bound"].denominator],
                                    "coeffs_k": ({str(k): [ck.numerator, ck.denominator] for k, ck in c["coeffs_k"].items()}
                                                 if c["coeffs_k"] is not None else None),
                                    "meta": c["meta"],
                                })
                        cert = {
                            "scheme": "quaternary_hamming",
                            "n": n, "d": d, "M": M,
                            "var_indices": var_indices,
                            "v_eq": [v_frac.numerator, v_frac.denominator],
                            "farkas_value": [farkas_val.numerator, farkas_val.denominator],
                            "farkas_value_float": float(farkas_val),
                            "num_active_cuts": len(active_terms),
                            "active_cuts": active_terms,
                        }
                        return True, cert, {"round": rnd, "z_opt": z_opt, "elapsed": time.time() - t0, "total_cuts": len(cuts)}
            return False, None, {"error": "rationalization_failed", "z_opt": z_opt, "round": rnd}

        if not use_subgroups or (time.time() - t0) > time_limit_s:
            break

        x = {0: 1.0}
        for idx, i in enumerate(var_indices):
            x[i] = float(res.x[idx])
        Y = {k: M * sum(K[k][i] * x[i] for i in [0] + var_indices) for k in range(1, n + 1)}
        c_w = {k: max(0.0, Y[k] / denom_k[k]) for k in range(1, n + 1)}
        p_w = {j: max(0.0, x.get(j, 0.0) / denom_k[j]) for j in range(1, n + 1)}

        good_c = sorted(range(1, n + 1), key=lambda k: c_w[k])[:min(6, n)]
        good_p = [w for w in range(1, n + 1) if p_w[w] < 1e-9]
        if not good_p:
            good_p = sorted(range(1, n + 1), key=lambda k: p_w[k])[:min(6, n)]

        added = 0
        # Dual C99 pricing: F_2-dim m = 2..min(10, 2n-1)
        for m in range(2, min(11, 2 * n)):
            rho = rho_pow2(m, M)
            if rho == 0:
                continue
            n_trials = 40 if m <= 6 else (20 if m <= 8 else 10)
            n_cand = 40 if m <= 6 else (25 if m <= 8 else 16)
            val, basis = call_c_pricer_f4(n, m, c_w, good_c, n_trials, n_cand,
                                          seed=200000 * (rnd + 1) + 1000 * m + 7)
            if basis and val < rho * (1.0 - 1e-6):
                sz, om = span_and_omega_f4_packed(basis)
                if sz == (1 << m):
                    key = (m, tuple(sorted(om.items())))
                    if key not in seen_dual:
                        seen_dual.add(key)
                        coeffs_k = {k: Fraction(cnt, denom_k[k]) for k, cnt in om.items()}
                        add_Y_lower(f"c_dual_m{m}_r{rnd}", coeffs_k, Fraction(rho),
                                    {"family": "integrality", "m_f2": m, "basis_packed": basis, "omega": om})
                        added += 1

        # Primal C99 pricing: F_2-dim r = 1..min(10, 2n-1)
        for r in range(1, min(11, 2 * n)):
            m_dual = 2 * n - r
            rho = rho_pow2(m_dual, M)
            target = (M * M + rho) / ((1 << m_dual) * M) - 1.0
            if target <= 1e-9:
                continue
            n_trials = 40 if r <= 6 else (20 if r <= 8 else 10)
            n_cand = 40 if r <= 6 else (25 if r <= 8 else 16)
            val, basis = call_c_pricer_f4(n, r, p_w, good_p, n_trials, n_cand,
                                          seed=700000 * (rnd + 1) + 1000 * r + 13)
            if basis and val < target * (1.0 - 1e-6):
                sz, om = span_and_omega_f4_packed(basis)
                if sz == (1 << r):
                    pkey = (r, tuple(sorted(om.items())))
                    if pkey not in seen_primal:
                        seen_primal.add(pkey)
                        add_primal_integrality(f"c_primal_m{m_dual}_r{rnd}", m_dual, basis, om)
                        added += 1

        if added == 0:
            break

    return False, None, {"round": rnd, "z_opt": z_opt, "elapsed": time.time() - t0, "total_cuts": len(cuts)}


def independent_verify_quaternary_cert(cert: dict) -> tuple[bool, str]:
    """100% independent blind verification using ONLY exact integer & Fraction arithmetic."""
    if cert.get("trivial_capacity"):
        s, U_s, M = cert["s"], cert["U_s"], cert["M"]
        if M > (4 ** s) * U_s:
            return True, f"VERIFIED TRIVIAL CAPACITY: M={M} > 4^{s} * {U_s}"
        return False, "invalid trivial capacity"

    n = cert["n"]
    d = cert["d"]
    M = cert["M"]
    var_indices = list(range(d, n + 1))
    if var_indices != cert["var_indices"]:
        return False, "var_indices mismatch"

    K = {k: {i: krawtchouk_quaternary(n, k, i) for i in [0] + var_indices} for k in range(n + 1)}
    denom_k = {k: (3 ** k) * math.comb(n, k) for k in range(n + 1)}
    v_eq = Fraction(cert["v_eq"][0], cert["v_eq"][1])
    col_sums = [Fraction(0) for _ in var_indices]
    rhs_sum = Fraction(0)

    for term in cert["active_cuts"]:
        u = Fraction(term["multiplier"][0], term["multiplier"][1])
        if u < 0:
            return False, f"negative multiplier in {term['name']}"
        bound = Fraction(term["bound"][0], term["bound"][1])
        meta = term["meta"]
        fam = meta["family"]

        if fam == "delsarte":
            k = meta["k"]
            coeffs_k = {int(kk): Fraction(v[0], v[1]) for kk, v in term["coeffs_k"].items()}
            expected_lb = Fraction(denom_k[k]) if (M % 2 == 1) else Fraction(0)
            if coeffs_k != {k: Fraction(1)} or bound > expected_lb:
                return False, f"invalid delsarte/odd-floor cut {term['name']}"
            for idx, i in enumerate(var_indices):
                col_sums[idx] += u * (-M * K[k][i])
            rhs_sum += u * (M * K[k][0] - bound)
        elif fam == "capacity":
            s = meta["s"]
            U_s = meta["U_s"]
            coeffs_k = {int(kk): Fraction(v[0], v[1]) for kk, v in term["coeffs_k"].items()}
            expected_ub = Fraction(capacity_rhs_4(s, M, U_s))
            expected_coeffs = {k: Fraction(math.comb(s, k), math.comb(n, k)) for k in range(1, s + 1)}
            if coeffs_k != expected_coeffs or bound < expected_ub:
                return False, f"invalid capacity cut {term['name']}"
            const_term = sum(ck * M * K[k][0] for k, ck in coeffs_k.items())
            for idx, i in enumerate(var_indices):
                val = sum(ck * M * K[k][i] for k, ck in coeffs_k.items())
                col_sums[idx] += u * val
            rhs_sum += u * (bound - const_term)
        elif fam == "integrality":
            m = meta["m_f2"]
            basis = meta["basis_packed"]
            if len(basis) != m or any(v < 0 or v >= (1 << (2 * n)) for v in basis):
                return False, f"invalid basis shape in {term['name']}"
            sz, omega = span_and_omega_f4_packed(basis)
            if sz != (1 << m):
                return False, f"basis not linearly independent over F_2 in {term['name']}"
            coeffs_k = {int(kk): Fraction(v[0], v[1]) for kk, v in term["coeffs_k"].items()}
            expected_coeffs = {k: Fraction(cnt, denom_k[k]) for k, cnt in omega.items()}
            expected_lb = Fraction(rho_pow2(m, M))
            if coeffs_k != expected_coeffs or bound > expected_lb:
                return False, f"invalid integrality cut {term['name']}"
            const_term = sum(ck * M * K[k][0] for k, ck in coeffs_k.items())
            for idx, i in enumerate(var_indices):
                val = sum(ck * M * K[k][i] for k, ck in coeffs_k.items())
                col_sums[idx] += u * (-val)
            rhs_sum += u * (const_term - bound)
        elif fam == "primal_integrality":
            m_dual = meta["m_dual"]
            r_f2 = meta["r_f2"]
            if m_dual + r_f2 != 2 * n:
                return False, f"m_dual + r_f2 != 2n in {term['name']}"
            basis_V = meta["basis_V_packed"]
            if len(basis_V) != r_f2 or any(v < 0 or v >= (1 << (2 * n)) for v in basis_V):
                return False, f"invalid basis_V shape in {term['name']}"
            if r_f2 <= 14:
                sz, omega_V = span_and_omega_f4_packed(basis_V)
                if sz != (1 << r_f2):
                    return False, f"basis_V not linearly independent over F_2 in {term['name']}"
            else:
                # For large coordinate basis_V (r_f2 > 14), verify it is the exact standard coordinate basis
                full = r_f2 // 2
                rem = r_f2 % 2
                expected_basis = []
                for j in range(full):
                    expected_basis.append(1 << (2 * j))
                    expected_basis.append(2 << (2 * j))
                if rem:
                    expected_basis.append(1 << (2 * full))
                if basis_V != expected_basis:
                    return False, f"large basis_V not standard coordinate basis in {term['name']}"
                omega_V = {}
                for j in range(1, full + rem + 1):
                    cnt = (3 ** j) * math.comb(full, j)
                    if rem:
                        cnt += (3 ** (j - 1)) * math.comb(full, j - 1)
                    if cnt > 0:
                        omega_V[j] = cnt
            expected_lb = Fraction(rho_pow2(m_dual, M))
            if bound > expected_lb:
                return False, f"invalid primal_integrality bound in {term['name']}"
            scale = (1 << m_dual) * M
            for idx, j in enumerate(var_indices):
                col_sums[idx] += u * (-Fraction(scale * omega_V.get(j, 0), denom_k[j]))
            rhs_sum += u * Fraction(scale - (M * M + bound))
        else:
            return False, f"unknown family {fam}"

    for idx, i in enumerate(var_indices):
        if col_sums[idx] + v_eq < 0:
            return False, f"dual feasibility failed at i={i}: {col_sums[idx] + v_eq}"

    farkas_val = rhs_sum + v_eq * (M - 1)
    if farkas_val >= 0:
        return False, f"farkas_val >= 0: {farkas_val}"

    return True, f"VERIFIED EXACT: farkas_val = {float(farkas_val):.6e} < 0 ({len(cert['active_cuts'])} active cuts)"


def sweep_quaternary_d(d: int) -> dict:
    t0 = time.time()
    best_ub = {k: v for k, v in BROUWER_Q4_UB.items() if k[1] == d}
    rows = []
    certs = {}
    records = []

    for n in range(6, 13):
        L_star = classic_delsarte_quaternary(n, d)
        L_floor = int(math.floor(L_star + 1e-9))
        brw = BROUWER_Q4_UB[(n, d)]
        lb = BROUWER_Q4_LB[(n, d)]

        U_table = {}
        for s in range(1, min(6, n - d + 1)):
            if (n - s, d) in best_ub:
                U_table[s] = best_ub[(n - s, d)]

        if brw <= lb:
            rows.append({
                "n": n, "d": d, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                "brouwer_ub": brw, "brouwer_lb": lb, "new_ub": brw,
                "net_drop_vs_delsarte": L_floor - brw, "net_drop_vs_brouwer": 0,
                "record_break": False, "status": "EXACT (LB=UB)"
            })
            continue

        struct_cache = []
        for sname, m, basis in structured_quaternary_subgroups(n):
            if m > 10:
                continue
            sz, om = span_and_omega_f4_packed(basis)
            if sz == (1 << m):
                struct_cache.append((sname, m, basis, om))

        trivial_ub = brw
        trivial_cert = None
        for s, U_s in sorted(U_table.items()):
            cap_bound = (4 ** s) * U_s
            if cap_bound < trivial_ub:
                trivial_ub = cap_bound
                trivial_cert = {
                    "scheme": "quaternary_hamming", "n": n, "d": d, "M": cap_bound + 1,
                    "trivial_capacity": True, "s": s, "U_s": U_s
                }

        start_M = min(L_floor, trivial_ub)
        cache_test = {}

        def test_M(M_cand: int, max_r: int = 10, tlim: float = 5.0):
            if M_cand <= lb:
                return False, None, {"skipped": "le_lb"}
            if M_cand in cache_test:
                return cache_test[M_cand]
            inf, cert, diag = solve_and_certify_quaternary(
                n, d, M_cand, U_table,
                use_odd_floor=True, use_capacity=True, use_subgroups=True,
                max_rounds=max_r, time_limit_s=tlim, struct_cache=struct_cache
            )
            if inf and cert is not None:
                ok, msg = independent_verify_quaternary_cert(cert)
                assert ok, f"Q4 Verification FAILED ({n},{d}) M={M_cand}: {msg}"
                res_tup = (True, cert, {"verify_msg": msg, **diag})
            else:
                res_tup = (False, None, diag)
            cache_test[M_cand] = res_tup
            return res_tup

        best_excl_M = (trivial_ub + 1) if trivial_cert is not None else None
        best_excl_cert = trivial_cert
        best_excl_diag = {"verify_msg": "VERIFIED TRIVIAL CAPACITY"} if trivial_cert is not None else None

        # Initial residue-aware probe: start_M, start_M-1 (always catches odd M!), plus peak-rho_m probes
        probes = [start_M, start_M - 1]
        window_hi = start_M - 2
        window_lo = max(lb + 1, start_M - min(128, max(20, (start_M - lb) // 8)))
        if window_hi >= window_lo:
            for m_pk in (6, 8, 10):
                q_m = 1 << m_pk
                best_c = None
                best_sc = -1
                for cand in range(window_hi, max(window_lo - 1, window_hi - q_m), -1):
                    if cand % 2 == 0:
                        continue
                    sc = rho_pow2(m_pk, cand)
                    if sc > best_sc:
                        best_sc = sc
                        best_c = cand
                if best_c is not None and best_c not in probes:
                    probes.append(best_c)

        for mc in probes:
            if best_excl_M is not None and mc >= best_excl_M:
                continue
            inf, cert, diag = test_M(mc, max_r=10, tlim=4.5)
            if inf and cert is not None:
                if best_excl_M is None or mc < best_excl_M:
                    best_excl_M = mc
                    best_excl_cert = cert
                    best_excl_diag = diag

        if best_excl_M is not None:
            step = 1
            lo_feas = lb
            hi_excl = best_excl_M
            while hi_excl - step > lb:
                cand = hi_excl - step
                if cand % 2 == 0 and cand - 1 > lb:
                    cand -= 1
                inf, cert, diag = test_M(cand, max_r=9, tlim=4.0)
                if inf and cert is not None:
                    hi_excl = cand
                    best_excl_M = cand
                    best_excl_cert = cert
                    best_excl_diag = diag
                    step = min(step * 2, max(16, (hi_excl - lb) // 4))
                else:
                    lo_feas = max(lo_feas, cand)
                    break

            for _ in range(12):
                if hi_excl - lo_feas <= 4:
                    break
                mid = (lo_feas + hi_excl) // 2
                if mid % 2 == 0 and mid - 1 > lo_feas:
                    mid -= 1
                inf, cert, diag = test_M(mid, max_r=9, tlim=4.0)
                if inf and cert is not None:
                    hi_excl = mid
                    if mid < best_excl_M:
                        best_excl_M = mid
                        best_excl_cert = cert
                        best_excl_diag = diag
                else:
                    lo_feas = mid

            fine_stop = max(lb + 1, best_excl_M - 12)
            for mc in range(best_excl_M - 1, fine_stop - 1, -1):
                inf, cert, diag = test_M(mc, max_r=10, tlim=4.0)
                if inf and cert is not None:
                    if mc < best_excl_M:
                        best_excl_M = mc
                        best_excl_cert = cert
                        best_excl_diag = diag

        new_ub = (best_excl_M - 1) if best_excl_M is not None else brw
        is_record = new_ub < brw
        if is_record:
            best_ub[(n, d)] = new_ub

        odd_floor_decisive = False
        self_contained_no_cap = False
        if is_record and best_excl_cert is not None:
            if not best_excl_cert.get("trivial_capacity"):
                if best_excl_M % 2 == 1:
                    inf_no, _, _ = solve_and_certify_quaternary(
                        n, d, best_excl_M, U_table,
                        use_odd_floor=False, use_capacity=True, use_subgroups=True,
                        max_rounds=10, time_limit_s=5.0, struct_cache=struct_cache
                    )
                    odd_floor_decisive = (not inf_no)
                used_cap = any(c["meta"]["family"] == "capacity" for c in best_excl_cert["active_cuts"])
                if not used_cap:
                    self_contained_no_cap = True
                else:
                    inf_nc, cert_nc, diag_nc = solve_and_certify_quaternary(
                        n, d, best_excl_M, {},
                        use_odd_floor=True, use_capacity=False, use_subgroups=True,
                        max_rounds=10, time_limit_s=5.0, struct_cache=struct_cache
                    )
                    if inf_nc and cert_nc is not None:
                        ok_nc, msg_nc = independent_verify_quaternary_cert(cert_nc)
                        if ok_nc:
                            self_contained_no_cap = True
                            best_excl_cert = cert_nc
                            best_excl_diag = {"verify_msg": msg_nc, **diag_nc}

            cert_key = f"A4({n},{d})_M{best_excl_M}"
            certs[cert_key] = {
                "n": n, "d": d, "M": best_excl_M, "new_ub": new_ub,
                "brouwer_ub": brw, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                "net_drop_vs_brouwer": brw - new_ub, "net_drop_vs_delsarte": L_floor - new_ub,
                "odd_floor_decisive": odd_floor_decisive,
                "self_contained_no_cap": self_contained_no_cap,
                "U_table_used": {str(k): v for k, v in U_table.items()},
                "diag": best_excl_diag,
                "cert": best_excl_cert,
            }
            records.append({
                "n": n, "d": d, "M_excluded": best_excl_M, "new_ub": new_ub,
                "brouwer_ub": brw, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                "net_drop_vs_brouwer": brw - new_ub, "net_drop_vs_delsarte": L_floor - new_ub,
                "odd_floor_decisive": odd_floor_decisive,
                "self_contained_no_cap": self_contained_no_cap,
                "num_active_cuts": 0 if best_excl_cert.get("trivial_capacity") else best_excl_cert["num_active_cuts"],
                "cert_key": cert_key,
            })
        elif L_floor > brw:
            # Also check beating classical Delsarte LP floor
            inf_d, cert_d, diag_d = test_M(L_floor, max_r=8, tlim=3.5)
            if inf_d and cert_d is not None:
                certs[f"A4({n},{d})_M{L_floor}"] = {
                    "n": n, "d": d, "M": L_floor, "new_ub": L_floor - 1,
                    "brouwer_ub": brw, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                    "diag": diag_d, "cert": cert_d,
                }

        status = (
            f"RECORD! -{brw - new_ub} vs Brw"
            + (" [SELF]" if self_contained_no_cap else " [CAP]")
            + (" [ODD]" if odd_floor_decisive else "")
            if is_record else f"feasible at <= {brw}"
        )
        rows.append({
            "n": n, "d": d, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
            "brouwer_ub": brw, "brouwer_lb": lb, "new_ub": new_ub,
            "M_excluded": best_excl_M,
            "net_drop_vs_delsarte": L_floor - new_ub,
            "net_drop_vs_brouwer": brw - new_ub,
            "record_break": is_record,
            "odd_floor_decisive": odd_floor_decisive,
            "self_contained_no_cap": self_contained_no_cap,
            "status": status,
        })
        print(
            f"[Q4 d={d}] ({n:2d},{d}) | Del={L_star:10.2f} | Brw={brw:7d} | LB={lb:7d} | "
            f"New={new_ub:7d} | vsBrw={brw-new_ub:5d} | {status}",
            flush=True
        )

    return {"d": d, "elapsed": round(time.time() - t0, 2), "rows": rows, "certs": certs, "records": records}


def main():
    t0 = time.time()
    out_dir = Path("/workspace/llmwork/bpcp-codes-202612/certificates")
    out_dir.mkdir(parents=True, exist_ok=True)

    print("Step 1: Running exact n=3 quaternary Krawtchouk + odd-M + subgroup integrality verification...", flush=True)
    n3_check = verify_small_n3()
    print(f"  n=3 exact verification: {n3_check}", flush=True)

    print("Step 2: Launching parallel quaternary sweep n in [6, 12], d in {3, 4, 5}...", flush=True)
    all_rows, all_certs, all_records = [], {}, []
    with concurrent.futures.ProcessPoolExecutor(max_workers=3) as ex:
        futs = {ex.submit(sweep_quaternary_d, d): d for d in [3, 4, 5]}
        results = {}
        for fut in concurrent.futures.as_completed(futs):
            d = futs[fut]
            results[d] = fut.result()

    for d in [3, 4, 5]:
        r = results[d]
        all_rows.extend(r["rows"])
        all_certs.update(r["certs"])
        all_records.extend(r["records"])

    reverify_pass = 0
    for key, entry in all_certs.items():
        ok, msg = independent_verify_quaternary_cert(entry["cert"])
        assert ok, f"FINAL Q4 BLIND VERIFY FAILED for {key}: {msg}"
        reverify_pass += 1

    payload = {
        "elapsed_sec": round(time.time() - t0, 2),
        "n3_exact_verification": n3_check,
        "num_scanned": len(all_rows),
        "num_verified_certs": len(all_certs),
        "blind_reverify_pass": reverify_pass,
        "num_record_breaks": len(all_records),
        "record_breaks": all_records,
        "summary_table": all_rows,
        "certificates": all_certs,
    }
    out_path = out_dir / "quaternary_farkas_certs.json"
    out_path.write_text(json.dumps(payload, indent=2))
    print(f"\n=== QUATERNARY SWEEP COMPLETE in {payload['elapsed_sec']}s ===", flush=True)
    print(f"Scanned: {len(all_rows)} | Record breaks vs Brouwer: {len(all_records)} | Blind-verified certs: {reverify_pass}/{len(all_certs)}", flush=True)
    for rec in all_records:
        print(
            f"  Q4 RECORD A_4({rec['n']:2d},{rec['d']}) <= {rec['new_ub']} (Brouwer {rec['brouwer_ub']}, -{rec['net_drop_vs_brouwer']}; "
            f"Delsarte {rec['delsarte_lp']}, -{rec['net_drop_vs_delsarte']}) "
            f"cuts={rec['num_active_cuts']} self={rec['self_contained_no_cap']} odd={rec['odd_floor_decisive']}",
            flush=True
        )
    print(f"Saved to {out_path}", flush=True)


if __name__ == "__main__":
    main()
