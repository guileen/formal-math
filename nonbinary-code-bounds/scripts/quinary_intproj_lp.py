#!/usr/bin/env python3
"""
Task A (C86D9-20261214-04): Quinary Codes A_5(n, d) Subspace Integer-Projection LP
+ Galois-Orbit AM-GM Cyclotomic Norm Obstruction Z[zeta_5]
+ Small-Sample Exact Enumeration (n=2, 3)
+ Full Sweep for n in [6, 11], d in {3, 4, 5}
+ 100% Independent fractions.Fraction Blind Certification.
"""
import cmath
import concurrent.futures
import ctypes
import itertools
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

_LIB_PATH = Path("/workspace/llmwork/bpcp-codes-202612/c_pricer/libquinary_pricer.so")
_LIB = ctypes.CDLL(str(_LIB_PATH))
_LIB.price_f5_subspace.argtypes = [
    ctypes.c_int,
    ctypes.c_int,
    ctypes.POINTER(ctypes.c_double),
    ctypes.POINTER(ctypes.c_int),
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint8),
]
_LIB.price_f5_subspace.restype = ctypes.c_double


# Brouwer published 5-ary table A_5(n, d) (live-fetched from https://www.win.tue.nl/~aeb/codes/5ary-1.html, 2026-11-25)
BROUWER_UB_5 = {
    # d = 3
    (4, 3): 25, (5, 3): 125, (6, 3): 625,
    (7, 3): 2291, (8, 3): 9672, (9, 3): 44642, (10, 3): 217013, (11, 3): 1085053,
    # d = 4
    (5, 4): 25, (6, 4): 125,
    (7, 4): 489, (8, 4): 2291, (9, 4): 9672, (10, 4): 44642, (11, 4): 217013,
    # d = 5
    (6, 5): 25,
    (7, 5): 87, (8, 5): 435, (9, 5): 2152, (10, 5): 9559, (11, 5): 44379,
}

BROUWER_LB_5 = {
    # d = 3
    (4, 3): 25, (5, 3): 125, (6, 3): 625,
    (7, 3): 1601, (8, 3): 7985, (9, 3): 31040, (10, 3): 125000, (11, 3): 468750,
    # d = 4
    (5, 4): 25, (6, 4): 125,
    (7, 4): 263, (8, 4): 1225, (9, 4): 4500, (10, 4): 18750, (11, 4): 78125,
    # d = 5
    (6, 5): 25,
    (7, 5): 57, (8, 5): 257, (9, 5): 905, (10, 5): 3125, (11, 5): 15625,
}


def krawtchouk_quinary(n: int, k: int, i: int) -> int:
    total = 0
    for j in range(min(k, i) + 1):
        if k - j <= n - i:
            sign = -1 if (j % 2 == 1) else 1
            total += sign * (4 ** (k - j)) * math.comb(i, j) * math.comb(n - i, k - j)
    return total


def rho5(t: int, M: int) -> int:
    q = 5 ** t
    r = M % q
    return r * (q - r)


def capacity_rhs_5(s: int, M: int, U_s: int) -> int:
    if M > (5 ** s) * U_s:
        return -1
    Q, R = divmod(M, U_s)
    return (5 ** s) * (Q * U_s * U_s + R * R) - M * M


def span_and_omega_f5(basis: list[list[int]]) -> tuple[int, dict[int, int]]:
    if not basis:
        return 1, {}
    n = len(basis[0])
    span = [tuple([0] * n)]
    for b in basis:
        new_elems = []
        for u in span:
            for c in (1, 2, 3, 4):
                new_elems.append(tuple((u[j] + c * b[j]) % 5 for j in range(n)))
        span.extend(new_elems)
    uniq = set(span)
    omega = {}
    for u in uniq:
        w = sum(1 for x in u if x != 0)
        if w > 0:
            omega[w] = omega.get(w, 0) + 1
    return len(uniq), omega


def classic_delsarte_quinary(n: int, d: int) -> float:
    vi = list(range(d, n + 1))
    A_ub = [[-float(krawtchouk_quinary(n, k, i)) for i in vi] for k in range(1, n + 1)]
    b_ub = [float(krawtchouk_quinary(n, k, 0)) for k in range(1, n + 1)]
    res = linprog([-1.0] * len(vi), A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)] * len(vi), method="highs")
    assert res.success
    return 1.0 - float(res.fun)


def verify_small_enumeration_f5() -> dict:
    """
    Exact small-sample verification on F_5^n (n = 2 and n = 3):
      1. Quinary Krawtchouk identity Y_k = M * sum_i K_k^(5)(i) x_i.
      2. Monomial-averaged dual & primal cell-integrality inequalities.
      3. Galois-Orbit AM-GM cyclotomic norm lower bound:
         - Pointwise |S_a|^2 can be < 1 (e.g. |1 + zeta_5^2|^2 = (3 - sqrt(5))/2 ~ 0.381966 < 1).
         - Yet for every Galois orbit {c*a : c in F_5^x}, whenever 5 !| M:
           N_{Q(zeta_5)/Q}(S_a) == 1 (mod 5), N >= 1,
           sum_{c=1}^4 |S_{ca}|^2 >= rho_5(M) >= 4,
           and Y_k >= 4^k * C(n, k) (and sharply Y_k >= rho_5(M) * 4^(k-1) * C(n, k)).
    """
    zeta = cmath.exp(2j * math.pi / 5.0)
    zeta_pow = [zeta ** r for r in range(5)]

    # 1. Explicit pointwise counterexample S = 1 + zeta_5^2
    s_ex = 1.0 + zeta_pow[2]
    s_ex_sq = abs(s_ex) ** 2
    s_ex2_sq = abs(1.0 + zeta_pow[4]) ** 2
    orbit_sum_ex = 2.0 * (s_ex_sq + s_ex2_sq)
    norm_ex = s_ex_sq * s_ex2_sq
    assert abs(s_ex_sq - (3.0 - math.sqrt(5.0)) / 2.0) < 1e-12
    assert s_ex_sq < 0.4
    assert abs(norm_ex - 1.0) < 1e-12
    assert abs(orbit_sum_ex - 6.0) < 1e-12

    rng = random.Random(2026121405)
    kraw_checks = 0
    orbit_checks = 0
    pointwise_lt1_hits = 0
    dual_cut_checks = 0
    primal_cut_checks = 0
    min_orbit_ratio_mod14 = 1e9
    min_orbit_ratio_mod23 = 1e9

    for n in (2, 3):
        all_vecs = list(itertools.product(range(5), repeat=n))
        # Partition nonzero vectors into Galois orbits {c*a : c=1..4}
        orbits_by_k = {k: [] for k in range(1, n + 1)}
        seen_a = set()
        for a in all_vecs:
            w = sum(1 for x in a if x != 0)
            if w == 0 or a in seen_a:
                continue
            orb = [tuple((c * a[j]) % 5 for j in range(n)) for c in (1, 2, 3, 4)]
            for b in orb:
                seen_a.add(b)
            orbits_by_k[w].append(orb)

        # Build test subspaces W subset F_5^n of dim t = 1..n-1
        test_subspaces = []
        if n == 2:
            test_subspaces = [
                (1, [[1, 0]]),
                (1, [[1, 1]]),
                (1, [[1, 2]]),
            ]
        else:
            test_subspaces = [
                (1, [[1, 0, 0]]),
                (1, [[1, 1, 0]]),
                (1, [[1, 1, 1]]),
                (2, [[1, 0, 0], [0, 1, 0]]),
                (2, [[1, 0, 1], [0, 1, 2]]),
                (2, [[1, 0, 4], [0, 1, 4]]),
            ]
        sub_info = []
        for t, basis in test_subspaces:
            sz, om = span_and_omega_f5(basis)
            assert sz == 5 ** t
            sub_info.append((t, basis, om))

        # Sample random codes of various sizes M (including 5 !| M and 5 | M)
        M_list = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19] if n == 2 else [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 23, 27, 31]
        for M in M_list:
            n_samp = 12 if n == 2 else 8
            for _ in range(n_samp):
                code = rng.sample(all_vecs, M)
                # Compute distance distribution x_i
                dist_cnt = [0] * (n + 1)
                for c1 in code:
                    for c2 in code:
                        wt = sum(1 for j in range(n) if c1[j] != c2[j])
                        dist_cnt[wt] += 1
                x = [cnt / M for cnt in dist_cnt]

                # Compute Y_k directly from character sums and check Krawtchouk identity + Galois orbits
                Y = {}
                for k in range(1, n + 1):
                    yk_direct = 0.0
                    for orb in orbits_by_k[k]:
                        orb_sum = 0.0
                        orb_prod = 1.0
                        for a in orb:
                            # Count inner products
                            nr = [0, 0, 0, 0, 0]
                            for c in code:
                                ip = sum(a[j] * c[j] for j in range(n)) % 5
                                nr[ip] += 1
                            sa = sum(nr[r] * zeta_pow[r] for r in range(5))
                            sq = abs(sa) ** 2
                            if M % 5 != 0 and sq < 1.0 - 1e-9:
                                pointwise_lt1_hits += 1
                            orb_sum += sq
                            orb_prod *= sq
                        yk_direct += orb_sum
                        if M % 5 != 0:
                            orbit_checks += 1
                            # N_{Q(zeta_5)/Q}(S_a) = sqrt(orb_prod) is integer == 1 (mod 5) >= 1
                            norm_val = math.sqrt(orb_prod)
                            norm_int = round(norm_val)
                            assert abs(norm_val - norm_int) < 1e-7, f"Non-integer norm {norm_val}"
                            assert norm_int >= 1 and norm_int % 5 == 1, f"Norm mod 5 failed: {norm_int}"
                            assert orb_sum >= 4.0 - 1e-9, f"AM-GM orbit sum < 4: {orb_sum}"
                            r5 = rho5(1, M)
                            assert orb_sum >= r5 - 1e-9, f"1D orbit sum < rho5(M): {orb_sum} vs {r5}"
                            if M % 5 in (1, 4):
                                min_orbit_ratio_mod14 = min(min_orbit_ratio_mod14, orb_sum)
                            else:
                                min_orbit_ratio_mod23 = min(min_orbit_ratio_mod23, orb_sum)

                    yk_kraw = M * sum(krawtchouk_quinary(n, k, i) * x[i] for i in range(n + 1))
                    assert abs(yk_direct - yk_kraw) < 1e-7, f"Krawtchouk mismatch: {yk_direct} vs {yk_kraw}"
                    kraw_checks += 1
                    Y[k] = yk_direct

                    # Check universal floor Y_k >= 4^k C(n,k) and sharp floor Y_k >= rho5(1,M)*4^(k-1)*C(n,k)
                    if M % 5 != 0:
                        floor_amgm = (4 ** k) * math.comb(n, k)
                        floor_sharp = rho5(1, M) * (4 ** (k - 1)) * math.comb(n, k)
                        assert yk_direct >= floor_amgm - 1e-7
                        assert yk_direct >= floor_sharp - 1e-7

                # Check dual and primal subgroup inequalities
                denom_k = {k: (4 ** k) * math.comb(n, k) for k in range(1, n + 1)}
                for t, basis, om in sub_info:
                    lhs_dual = sum((cnt / denom_k[k]) * Y[k] for k, cnt in om.items())
                    assert lhs_dual >= rho5(t, M) - 1e-7, f"Dual cut violated: {lhs_dual} < {rho5(t, M)}"
                    dual_cut_checks += 1

                    t_dual = n - t
                    lhs_primal = (5 ** t_dual) * M * (1.0 + sum((cnt / denom_k[j]) * x[j] for j, cnt in om.items()))
                    rhs_primal = M * M + rho5(t_dual, M)
                    assert lhs_primal >= rhs_primal - 1e-7, f"Primal cut violated: {lhs_primal} < {rhs_primal}"
                    primal_cut_checks += 1

    return {
        "status": "PASS",
        "pointwise_counterexample": {
            "S_a": "1 + zeta_5^2",
            "abs_Sa_sq": round(s_ex_sq, 9),
            "abs_S2a_sq": round(s_ex2_sq, 9),
            "cyclotomic_norm": round(norm_ex, 9),
            "galois_orbit_sum": round(orbit_sum_ex, 9),
        },
        "krawtchouk_identities_verified": kraw_checks,
        "galois_orbits_verified_5ndivM": orbit_checks,
        "pointwise_abs_Sa_sq_lt_1_observed": pointwise_lt1_hits,
        "min_orbit_sum_M_mod5_in_1_4": round(min_orbit_ratio_mod14, 6),
        "min_orbit_sum_M_mod5_in_2_3": round(min_orbit_ratio_mod23, 6),
        "dual_integrality_checks": dual_cut_checks,
        "primal_integrality_checks": primal_cut_checks,
    }


def structured_quinary_subspaces(n: int) -> list[tuple[str, int, list[list[int]]]]:
    """Rich library of structured linear subspaces W subset F_5^n."""
    subs = []

    # 1. Zero-sum subspaces of dim t on t+1 coords
    for t in range(2, min(6, n)):
        basis = []
        for j in range(1, t + 1):
            v = [0] * n
            v[0] = 1
            v[j] = 4
            basis.append(v)
        subs.append((f"zerosum_t{t}", t, basis))

    # 2. Quinary MDS Reed-Solomon / Simplex codes [5,2,4], [5,3,3], [6,2,5], [6,3,4], [6,4,3]
    if n >= 5:
        # Vandermonde on F_5 = {0,1,2,3,4}
        pts = [0, 1, 2, 3, 4]
        v_rows = [[pow(x, r, 5) for x in pts] + [0] * (n - 5) for r in range(4)]
        subs.append(("rs5_k2_t2", 2, v_rows[:2]))
        subs.append(("rs5_k3_t3", 3, v_rows[:3]))
        subs.append(("rs5_k4_t4", 4, v_rows[:4]))

    if n >= 6:
        # Extended RS / projective line P^1(F_5): [6,2,5]_5 (simplex), [6,3,4]_5 (self-dual MDS), [6,4,3]_5 (Hamming)
        g6_2 = [[1, 0, 1, 1, 1, 1], [0, 1, 1, 2, 3, 4]]
        subs.append(("simplex6_t2", 2, [r + [0] * (n - 6) for r in g6_2]))
        # [6,3,4]_5 self-dual MDS code: [I_3 | [[1,1,1],[1,2,3],[1,3,2]]]? Check orthogonality mod 5:
        # row0.row0 = 1+1+1+1 = 4 != 0. Instead use Vandermonde on {0,1,2,3,4,inf}:
        # f(x) = a + b*x + c*x^2, at inf -> c
        pts = [0, 1, 2, 3, 4]
        g6_3 = [
            [1, 1, 1, 1, 1, 0] + [0] * (n - 6),
            [0, 1, 2, 3, 4, 0] + [0] * (n - 6),
            [0, 1, 4, 4, 1, 1] + [0] * (n - 6),
        ]
        subs.append(("mds6_k3_t3", 3, g6_3))
        # [6,4,3]_5 perfect Hamming code (dual of [6,2,5]_5):
        g6_4 = [
            [1, 0, 0, 0, 4, 4] + [0] * (n - 6),
            [0, 1, 0, 0, 4, 3] + [0] * (n - 6),
            [0, 0, 1, 0, 4, 2] + [0] * (n - 6),
            [0, 0, 0, 1, 4, 1] + [0] * (n - 6),
        ]
        subs.append(("hamming6_t4", 4, g6_4))

    if n >= 8:
        # [8,4,4]_5 self-dual / optimal linear code (bordered circulant / double-simplex-like)
        P4 = [[0, 1, 1, 1], [1, 0, 1, 4], [1, 4, 0, 1], [1, 1, 4, 0]]
        b8 = []
        for r in range(4):
            v = [0] * n
            v[r] = 1
            for c in range(4):
                v[4 + c] = P4[r][c]
            b8.append(v)
        subs.append(("opt8_k4_t4", 4, b8))
        subs.append(("opt8_k4_sub3", 3, b8[:3]))

    if n >= 10:
        # Direct sum of two [5,2,4]_5 -> [10,4,4]_5
        pts = [0, 1, 2, 3, 4]
        r0 = [1, 1, 1, 1, 1]
        r1 = [0, 1, 2, 3, 4]
        b10_4 = [
            r0 + [0] * (n - 5),
            r1 + [0] * (n - 5),
            [0] * 5 + r0 + [0] * (n - 10),
            [0] * 5 + r1 + [0] * (n - 10),
        ]
        subs.append(("rs5_sum2_t4", 4, b10_4))
        # [10,5,6]_5? Actually [10,5,5]_5 / [10,5,6]_5 via Paley / QR(11) shortened or circulant!
        # Let's build QR(11) over F_5: QR mod 11 = {1,3,4,5,9}, NQR = {2,6,7,8,10}.
        #Wait: over F_5, build circulant of length 5 for [10,5,6]_5:
        # Check [I_5 | C_5] with first row of C_5 = [0, 1, 2, 2, 1] or [2, 1, 4, 4, 1]:
        # [2,1,4,4,1]: dot with self = 4+1+1+1+1 = 8 != 4. Try [1, 1, 4, 4, 1]? Wait [0,1,1,4,4] is skew-symmetric!
        # Try [0, 1, 2, 3, 4] circulant or QR mod 5: [1, 2, 4, 4, 2] -> wt=5, row0.row0 = 1+4+1+1+4=11=1 (not 4).
        # Let's use [I_5 | P5] with P5 circulant [1, 1, 1, 2, 3] and [0, 1, 1, 2, 4] (both span dim 5).
        for tag, crow in [("circ10a_t5", [0, 1, 1, 2, 4]), ("circ10b_t5", [1, 1, 2, 4, 3])]:
            b10 = []
            for r in range(5):
                v = [0] * n
                v[r] = 1
                for c in range(5):
                    v[5 + c] = crow[(c - r) % 5]
                b10.append(v)
            subs.append((tag, 5, b10))

    if n >= 11:
        # Quadratic residue code [11, 5, 6]_5 over F_5 (since 5 is a QR mod 11: 4^2 = 16 == 5 mod 11!)
        # Wait: idempotent / generator polynomial of QR(11) over F_5:
        # Compute via Vandermonde or check circulant of QR11 = {1, 3, 4, 5, 9}:
        # Over F_5, sum_{r in QR} x^r has eigenvalues at zeta_11^a. Let's construct exact QR(11) generator
        # using g(x) dividing x^11 - 1 over F_5: factor x^11 - 1 = (x-1)*g1(x)*g2(x) where deg(g1)=deg(g2)=5.
        # Exact factorization over F_5: g1(x) = x^5 + 2*x^4 + 4*x^3 + x^2 + x + 4 (let's verify in Python or compute!)
        # Actually compute g1(x) dynamically by polynomial division mod 5, or even simpler:
        # In F_5[x]/(x^11 - 1), let e(x) = sum_{r in QR11} x^r + c.
        # Compute exact generator of dim 5 (order 5^5 = 3125) via row-reduced basis of QR11 cyclic shifts!
        # Let's compute the exact factorization of x^11 - 1 over F_5 in a quick helper:
        qr11_g = [4, 1, 1, 4, 2, 1]  # will verify below; fallback if not divisor
        # Better: find exact deg-5 divisor of (x^11 - 1)/(x - 1) over F_5 deterministically in <1ms!
        # Wait: 5^4 = 625 monic deg-5 polynomials with constant term 1 or 4 -> instant!
        def find_qr11_gen():
            # Target: x^10 + x^9 + ... + x + 1 in F_5[x]
            target = [1] * 11
            for c0 in (1, 4):
                for c1 in range(5):
                    for c2 in range(5):
                        for c3 in range(5):
                            for c4 in range(5):
                                poly = [c0, c1, c2, c3, c4, 1]
                                rem = list(target)
                                for deg in range(10, 4, -1):
                                    coef = rem[deg] % 5
                                    if coef != 0:
                                        for j in range(6):
                                            rem[deg - 5 + j] = (rem[deg - 5 + j] - coef * poly[j]) % 5
                                if all(r == 0 for r in rem):
                                    return poly
            return None

        g5 = find_qr11_gen()
        if g5 is not None:
            # Generator for [11, 6, 5]_5 has 6 shifts of g5; for [11, 5, 6]_5 multiply by (x - 1)!
            # g6(x) = (x - 1) * g5(x) has degree 6, so 5 cyclic shifts give [11, 5, 6]_5!
            g6 = [0] * 7
            for j in range(6):
                g6[j + 1] = (g6[j + 1] + g5[j]) % 5
                g6[j] = (g6[j] - g5[j]) % 5
            b_qr11_5 = []
            for r in range(5):
                v = [0] * n
                for j in range(7):
                    v[r + j] = g6[j]
                b_qr11_5.append(v)
            subs.append(("qr11_t5", 5, b_qr11_5))
            subs.append(("qr11_sub4", 4, b_qr11_5[:4]))

    # 3. Disjoint blocks of weight w = 2, 3
    for w in (2, 3):
        for t in range(2, min(6, n // w + 1)):
            basis = []
            for j in range(t):
                v = [0] * n
                for k in range(w):
                    v[j * w + k] = 1
                basis.append(v)
            subs.append((f"block_w{w}_t{t}", t, basis))

    return subs


def call_c_pricer_f5(n: int, dim: int, cost_dict: dict[int, float], good_weights: list[int],
                     n_trials: int, n_cand: int, seed: int) -> tuple[float, list[list[int]]]:
    cost_arr = (ctypes.c_double * (n + 1))()
    cost_arr[0] = 0.0
    for k in range(1, n + 1):
        cost_arr[k] = float(cost_dict.get(k, 0.0))
    gw_arr = (ctypes.c_int * max(1, len(good_weights)))()
    for i, w in enumerate(good_weights):
        gw_arr[i] = int(w)
    out_basis = (ctypes.c_uint8 * (dim * n))()
    val = _LIB.price_f5_subspace(
        n, dim, cost_arr, gw_arr, len(good_weights), n_trials, n_cand, seed, out_basis
    )
    if val >= 1e299:
        return val, []
    basis = [[int(out_basis[r * n + c]) for c in range(n)] for r in range(dim)]
    return float(val), basis


def solve_and_certify_quinary(
    n: int,
    d: int,
    M: int,
    U_table: dict[int, int],
    use_galois_floor: bool = True,
    use_1d_sharpen: bool = True,
    use_capacity: bool = True,
    use_subspaces: bool = True,
    max_rounds: int = 12,
    time_limit_s: float = 8.0,
    struct_cache=None,
):
    t0 = time.time()
    var_indices = list(range(d, n + 1))
    K = {k: {i: krawtchouk_quinary(n, k, i) for i in [0] + var_indices} for k in range(n + 1)}
    denom_k = {k: (4 ** k) * math.comb(n, k) for k in range(n + 1)}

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

    def add_primal_integrality(name: str, t: int, basis_V: list[list[int]], omega_V: dict[int, int]):
        rho = rho5(t, M)
        scale = (5 ** t) * M
        row = [-Fraction(scale * omega_V.get(j, 0), denom_k[j]) for j in var_indices]
        rhs = Fraction(scale - (M * M + rho))
        add_raw_cut(name, row, rhs, "primal_integrality", None, Fraction(rho), {
            "family": "primal_integrality", "t": t, "r": n - t,
            "basis_V": basis_V, "omega_V": omega_V
        })

    # 1. Delsarte + Galois-Orbit AM-GM cyclotomic norm floor Y_k >= 4^k C(n,k) when 5 !| M
    for k in range(1, n + 1):
        lb = Fraction(denom_k[k]) if (use_galois_floor and (M % 5 != 0)) else Fraction(0)
        add_Y_lower(f"delsarte_k{k}", {k: Fraction(1)}, lb,
                    {"family": "delsarte", "k": k, "galois_amgm_floor": (use_galois_floor and (M % 5 != 0))})

    # 1b. Exact 1-D subspace sharpening (t=1, omega={k:4}, rho=6) when M == +-2 (mod 5)
    if use_subspaces and use_1d_sharpen and (M % 5 in (2, 3)):
        rho1 = rho5(1, M)  # = 6
        for k in range(1, n + 1):
            basis_1d = [[1 if j < k else 0 for j in range(n)]]
            omega_1d = {k: 4}
            coeffs_k = {k: Fraction(4, denom_k[k])}
            add_Y_lower(f"sub1d_k{k}", coeffs_k, Fraction(rho1),
                        {"family": "integrality", "t": 1, "basis": basis_1d, "omega": omega_1d})

    # 2. Shortening capacity inequalities
    if use_capacity:
        for s, U_s in sorted(U_table.items()):
            if s >= n:
                continue
            ub = capacity_rhs_5(s, M, U_s)
            if ub < 0:
                return True, {
                    "scheme": "quinary_hamming", "n": n, "d": d, "M": M,
                    "trivial_capacity": True, "s": s, "U_s": U_s
                }, {"elapsed": time.time() - t0, "round": -1}
            coeffs_k = {k: Fraction(math.comb(s, k), math.comb(n, k)) for k in range(1, s + 1)}
            add_Y_upper(f"cap_s{s}_U{U_s}", coeffs_k, Fraction(ub), {"family": "capacity", "s": s, "U_s": U_s})

    # 3. Coordinate + structured subspace integrality cuts
    seen_dual = set()
    seen_primal = set()
    if use_subspaces:
        for t in range(1, n):
            rho = rho5(t, M)
            if rho == 0:
                continue
            r = n - t
            basis_V = [[1 if j == idx else 0 for j in range(n)] for idx in range(r)]
            omega_V = {j: (4 ** j) * math.comb(r, j) for j in range(1, r + 1)}
            add_primal_integrality(f"coord_int_t{t}", t, basis_V, omega_V)
            seen_primal.add((r, tuple(sorted(omega_V.items()))))

        if struct_cache is None:
            struct_list = []
            for sname, t, basis in structured_quinary_subspaces(n):
                sz, omega = span_and_omega_f5(basis)
                if sz == 5 ** t:
                    struct_list.append((sname, t, basis, omega))
        else:
            struct_list = struct_cache

        for sname, t, basis, omega in struct_list:
            rho = rho5(t, M)
            if rho > 0:
                key = (t, tuple(sorted(omega.items())))
                if key not in seen_dual:
                    seen_dual.add(key)
                    coeffs_k = {k: Fraction(cnt, denom_k[k]) for k, cnt in omega.items()}
                    add_Y_lower(f"struct_{sname}", coeffs_k, Fraction(rho),
                                {"family": "integrality", "t": t, "basis": basis, "omega": omega})
            t_dual = n - t
            if t_dual >= 1:
                rho_d = rho5(t_dual, M)
                if rho_d > 0:
                    pkey = (t, tuple(sorted(omega.items())))
                    if pkey not in seen_primal:
                        seen_primal.add(pkey)
                        add_primal_integrality(f"struct_primal_{sname}", t_dual, basis, omega)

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
                            "scheme": "quinary_hamming",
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

        if not use_subspaces or (time.time() - t0) > time_limit_s:
            break

        x = {0: 1.0}
        for idx, i in enumerate(var_indices):
            x[i] = float(res.x[idx])
        Y = {k: M * sum(K[k][i] * x[i] for i in [0] + var_indices) for k in range(1, n + 1)}
        c_w = {k: max(0.0, Y[k] / denom_k[k]) for k in range(1, n + 1)}
        p_w = {j: max(0.0, x.get(j, 0.0) / denom_k[j]) for j in range(1, n + 1)}

        order_c = sorted(range(1, n + 1), key=lambda k: c_w[k])
        good_c = order_c[:min(6, n)]
        good_p = [w for w in range(1, n + 1) if p_w[w] < 1e-9]
        if not good_p:
            good_p = sorted(range(1, n + 1), key=lambda k: p_w[k])[:min(6, n)]

        added = 0
        # Dual C99 pricing: t = 2..min(5, n-1)
        max_t_dual = min(5, n - 1)
        for t in range(2, max_t_dual + 1):
            rho = rho5(t, M)
            if rho == 0:
                continue
            n_trials = 45 if t <= 3 else (22 if t == 4 else 8)
            n_cand = 40 if t <= 3 else (24 if t == 4 else 14)
            reps = 2 if t <= 4 else 1
            for rep in range(reps):
                val, basis = call_c_pricer_f5(n, t, c_w, good_c, n_trials, n_cand,
                                              seed=100000 * (rnd + 1) + 1000 * t + rep + 53)
                if not basis:
                    continue
                if val < rho * (1.0 - 1e-6):
                    sz, om = span_and_omega_f5(basis)
                    if sz != 5 ** t:
                        continue
                    key = (t, tuple(sorted(om.items())))
                    if key not in seen_dual:
                        seen_dual.add(key)
                        coeffs_k = {k: Fraction(cnt, denom_k[k]) for k, cnt in om.items()}
                        add_Y_lower(f"c_dual_t{t}_r{rnd}_{rep}", coeffs_k, Fraction(rho),
                                    {"family": "integrality", "t": t, "basis": basis, "omega": om})
                        added += 1

        # Primal C99 pricing: r = 1..min(5, n-1)
        max_r_primal = min(5, n - 1)
        for r in range(1, max_r_primal + 1):
            t = n - r
            rho = rho5(t, M)
            target = (M * M + rho) / ((5 ** t) * M) - 1.0
            if target <= 1e-9:
                continue
            n_trials = 45 if r <= 3 else (22 if r == 4 else 8)
            n_cand = 40 if r <= 3 else (24 if r == 4 else 14)
            reps = 2 if r <= 4 else 1
            for rep in range(reps):
                val, basis = call_c_pricer_f5(n, r, p_w, good_p, n_trials, n_cand,
                                              seed=500000 * (rnd + 1) + 1000 * r + rep + 71)
                if not basis:
                    continue
                if val < target * (1.0 - 1e-6):
                    sz, om = span_and_omega_f5(basis)
                    if sz != 5 ** r:
                        continue
                    key = (r, tuple(sorted(om.items())))
                    if key not in seen_primal:
                        seen_primal.add(key)
                        add_primal_integrality(f"c_primal_t{t}_r{rnd}_{rep}", t, basis, om)
                        added += 1

        if added == 0:
            break

    return False, None, {"round": rnd, "z_opt": z_opt, "elapsed": time.time() - t0, "total_cuts": len(cuts)}


def independent_verify_quinary_cert(cert: dict) -> tuple[bool, str]:
    """100% independent blind verification using ONLY exact integer & Fraction arithmetic."""
    if cert.get("trivial_capacity"):
        s, U_s, M = cert["s"], cert["U_s"], cert["M"]
        if M > (5 ** s) * U_s:
            return True, f"VERIFIED TRIVIAL CAPACITY: M={M} > 5^{s} * {U_s}"
        return False, "invalid trivial capacity"

    n = cert["n"]
    d = cert["d"]
    M = cert["M"]
    var_indices = list(range(d, n + 1))
    if var_indices != cert["var_indices"]:
        return False, "var_indices mismatch"

    K = {k: {i: krawtchouk_quinary(n, k, i) for i in [0] + var_indices} for k in range(n + 1)}
    denom_k = {k: (4 ** k) * math.comb(n, k) for k in range(n + 1)}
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
            expected_lb = Fraction(denom_k[k]) if (M % 5 != 0) else Fraction(0)
            if coeffs_k != {k: Fraction(1)} or bound > expected_lb:
                return False, f"invalid delsarte/galois cut {term['name']}"
            for idx, i in enumerate(var_indices):
                col_sums[idx] += u * (-M * K[k][i])
            rhs_sum += u * (M * K[k][0] - bound)
        elif fam == "capacity":
            s = meta["s"]
            U_s = meta["U_s"]
            coeffs_k = {int(kk): Fraction(v[0], v[1]) for kk, v in term["coeffs_k"].items()}
            expected_ub = Fraction(capacity_rhs_5(s, M, U_s))
            expected_coeffs = {k: Fraction(math.comb(s, k), math.comb(n, k)) for k in range(1, s + 1)}
            if coeffs_k != expected_coeffs or bound < expected_ub:
                return False, f"invalid capacity cut {term['name']}"
            const_term = sum(ck * M * K[k][0] for k, ck in coeffs_k.items())
            for idx, i in enumerate(var_indices):
                val = sum(ck * M * K[k][i] for k, ck in coeffs_k.items())
                col_sums[idx] += u * val
            rhs_sum += u * (bound - const_term)
        elif fam == "integrality":
            t = meta["t"]
            basis = meta["basis"]
            if len(basis) != t or any(len(v) != n or any(x not in (0, 1, 2, 3, 4) for x in v) for v in basis):
                return False, f"invalid basis shape in {term['name']}"
            sz, omega = span_and_omega_f5(basis)
            if sz != 5 ** t:
                return False, f"basis not linearly independent over F_5 in {term['name']}"
            coeffs_k = {int(kk): Fraction(v[0], v[1]) for kk, v in term["coeffs_k"].items()}
            expected_coeffs = {k: Fraction(cnt, denom_k[k]) for k, cnt in omega.items()}
            expected_lb = Fraction(rho5(t, M))
            if coeffs_k != expected_coeffs or bound > expected_lb:
                return False, f"invalid integrality cut {term['name']}"
            const_term = sum(ck * M * K[k][0] for k, ck in coeffs_k.items())
            for idx, i in enumerate(var_indices):
                val = sum(ck * M * K[k][i] for k, ck in coeffs_k.items())
                col_sums[idx] += u * (-val)
            rhs_sum += u * (const_term - bound)
        elif fam == "primal_integrality":
            t = meta["t"]
            r = meta["r"]
            if t + r != n:
                return False, f"t+r != n in {term['name']}"
            basis_V = meta["basis_V"]
            if len(basis_V) != r or any(len(v) != n or any(x not in (0, 1, 2, 3, 4) for x in v) for v in basis_V):
                return False, f"invalid basis_V shape in {term['name']}"
            sz, omega_V = span_and_omega_f5(basis_V)
            if sz != 5 ** r:
                return False, f"basis_V not linearly independent over F_5 in {term['name']}"
            expected_lb = Fraction(rho5(t, M))
            if bound > expected_lb:
                return False, f"invalid primal_integrality bound in {term['name']}"
            scale = (5 ** t) * M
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


def run_sanity_checks() -> list[dict]:
    """Verify known exact/lower-bound quinary codes remain LP-feasible."""
    known_codes = [
        (6, 3, 625, "Hamming [6,4,3]_5"),
        (6, 4, 125, "Extended RS [6,3,4]_5"),
        (6, 5, 25, "Simplex [6,2,5]_5"),
        (7, 3, 1601, "Known LB A_5(7,3) >= 1601"),
        (7, 4, 263, "Known LB A_5(7,4) >= 263"),
        (7, 5, 57, "Known LB A_5(7,5) >= 57"),
        (8, 3, 7985, "Known LB A_5(8,3) >= 7985"),
    ]
    out = []
    for n, d, M, label in known_codes:
        U_table = {}
        for s in range(1, min(5, n - d + 1)):
            if (n - s, d) in BROUWER_UB_5:
                U_table[s] = BROUWER_UB_5[(n - s, d)]
        inf, cert, diag = solve_and_certify_quinary(
            n, d, M, U_table,
            use_galois_floor=True, use_1d_sharpen=True, use_capacity=True, use_subspaces=True,
            max_rounds=6, time_limit_s=3.0
        )
        assert not inf, f"SANITY CHECK FAILED: known code {label} ({n},{d}) M={M} ruled infeasible!"
        out.append({"n": n, "d": d, "M": M, "label": label, "feasible": True})
    return out


def sweep_one_distance_f5(d: int) -> dict:
    t_d0 = time.time()
    best_ub = {k: v for k, v in BROUWER_UB_5.items() if k[1] == d}
    rows = []
    certs = {}
    records = []

    for n in range(6, 12):
        L_star = classic_delsarte_quinary(n, d)
        L_floor = int(math.floor(L_star + 1e-9))
        brw = BROUWER_UB_5[(n, d)]
        lb = BROUWER_LB_5[(n, d)]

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
            print(f"[d={d}] ({n:2d},{d}) | Del={L_star:11.2f} | Brw={brw:8d} | LB={lb:8d} | EXACT", flush=True)
            continue

        # Precompute structured subspaces for n
        struct_cache = []
        for sname, t, basis in structured_quinary_subspaces(n):
            sz, omega = span_and_omega_f5(basis)
            if sz == 5 ** t:
                struct_cache.append((sname, t, basis, omega))

        trivial_ub = brw
        trivial_cert = None
        for s, U_s in sorted(U_table.items()):
            cap_bound = (5 ** s) * U_s
            if cap_bound < trivial_ub:
                trivial_ub = cap_bound
                trivial_cert = {
                    "scheme": "quinary_hamming", "n": n, "d": d, "M": cap_bound + 1,
                    "trivial_capacity": True, "s": s, "U_s": U_s
                }

        start_M = min(L_floor, trivial_ub)
        cache_test = {}

        def test_M(M_cand: int, max_r: int = 10, tlim: float = 6.0):
            if M_cand <= lb:
                return False, None, {"skipped": "le_lb"}
            if M_cand in cache_test:
                return cache_test[M_cand]
            inf, cert, diag = solve_and_certify_quinary(
                n, d, M_cand, U_table,
                use_galois_floor=True, use_1d_sharpen=True, use_capacity=True, use_subspaces=True,
                max_rounds=max_r, time_limit_s=tlim, struct_cache=struct_cache
            )
            if inf and cert is not None:
                ok, msg = independent_verify_quinary_cert(cert)
                assert ok, f"Verification FAILED for ({n},{d}) M={M_cand}: {msg}"
                res_tup = (True, cert, {"verify_msg": msg, **diag})
            else:
                res_tup = (False, None, diag)
            cache_test[M_cand] = res_tup
            return res_tup

        best_excl_M = (trivial_ub + 1) if trivial_cert is not None else None
        best_excl_cert = trivial_cert
        best_excl_diag = {"verify_msg": "VERIFIED TRIVIAL CAPACITY"} if trivial_cert is not None else None

        # Step 1: Residue-aware initial probes (start_M, start_M-1, start_M-2, plus M==2,3 mod 5 & rho5 peaks)
        initial_probes = [start_M, start_M - 1, start_M - 2, start_M - 3]
        window_hi = start_M - 4
        window_lo = max(lb + 1, start_M - min(250, max(25, (start_M - lb) // 8)))
        if window_hi >= window_lo:
            for t_pk in (3, 4, 5):
                q_t = 5 ** t_pk
                best_cand = None
                best_score = -1
                for cand in range(window_hi, max(window_lo - 1, window_hi - min(q_t, 300)), -1):
                    if cand % 5 == 0:
                        continue
                    sc = rho5(t_pk, cand) + (10**12 if (cand % 5 in (2, 3)) else 0)
                    if sc > best_score:
                        best_score = sc
                        best_cand = cand
                if best_cand is not None and best_cand not in initial_probes:
                    initial_probes.append(best_cand)

        for mc in initial_probes:
            if best_excl_M is not None and mc >= best_excl_M:
                continue
            inf, cert, diag = test_M(mc, max_r=10, tlim=5.5)
            if inf and cert is not None:
                if best_excl_M is None or mc < best_excl_M:
                    best_excl_M = mc
                    best_excl_cert = cert
                    best_excl_diag = diag

        # Step 2: Push excluded M as low as possible
        if best_excl_M is not None:
            step = 1
            lo_feas = lb
            hi_excl = best_excl_M
            while hi_excl - step > lb:
                cand = hi_excl - step
                if cand % 5 == 0 and cand - 1 > lb:
                    cand -= 1
                inf, cert, diag = test_M(cand, max_r=9, tlim=5.0)
                if inf and cert is not None:
                    hi_excl = cand
                    best_excl_M = cand
                    best_excl_cert = cert
                    best_excl_diag = diag
                    step = min(step * 2, max(16, (hi_excl - lb) // 4))
                else:
                    # Try residue-shifted neighbor (M == 2 or 3 mod 5)
                    alt = cand
                    while alt > lb and alt % 5 not in (2, 3):
                        alt -= 1
                    if alt > lb and alt < hi_excl and alt != cand and step >= 4:
                        inf_a, cert_a, diag_a = test_M(alt, max_r=8, tlim=4.0)
                        if inf_a and cert_a is not None:
                            hi_excl = alt
                            best_excl_M = alt
                            best_excl_cert = cert_a
                            best_excl_diag = diag_a
                            step = min(step * 2, max(16, (hi_excl - lb) // 4))
                            continue
                    lo_feas = max(lo_feas, cand)
                    break

            # Binary search
            for _ in range(14):
                if hi_excl - lo_feas <= 5:
                    break
                mid = (lo_feas + hi_excl) // 2
                if mid % 5 == 0 and mid - 1 > lo_feas:
                    mid -= 1
                inf, cert, diag = test_M(mid, max_r=9, tlim=5.0)
                if inf and cert is not None:
                    hi_excl = mid
                    if mid < best_excl_M:
                        best_excl_M = mid
                        best_excl_cert = cert
                        best_excl_diag = diag
                else:
                    lo_feas = mid

            # Fine local sweep (up to 15 integers down to catch residue peaks!)
            fine_stop = max(lb + 1, best_excl_M - 15)
            for mc in range(best_excl_M - 1, fine_stop - 1, -1):
                inf, cert, diag = test_M(mc, max_r=10, tlim=5.0)
                if inf and cert is not None:
                    if mc < best_excl_M:
                        best_excl_M = mc
                        best_excl_cert = cert
                        best_excl_diag = diag

        new_ub = (best_excl_M - 1) if best_excl_M is not None else brw
        is_record = new_ub < brw
        if is_record:
            best_ub[(n, d)] = new_ub

        # Run ablations on record breaks
        galois_decisive = False
        galois_active = False
        self_contained_no_cap = False
        used_capacity = False
        if is_record and best_excl_cert is not None:
            if best_excl_cert.get("trivial_capacity"):
                used_capacity = True
                self_contained_no_cap = False
            else:
                used_capacity = any(c["meta"]["family"] == "capacity" for c in best_excl_cert["active_cuts"])
                # Prefer self-contained zero-capacity cert if achievable at exact same M
                if not used_capacity:
                    self_contained_no_cap = True
                else:
                    inf_nc, cert_nc, diag_nc = solve_and_certify_quinary(
                        n, d, best_excl_M, {},
                        use_galois_floor=True, use_1d_sharpen=True, use_capacity=False, use_subspaces=True,
                        max_rounds=12, time_limit_s=6.0, struct_cache=struct_cache
                    )
                    if inf_nc and cert_nc is not None:
                        ok_nc, msg_nc = independent_verify_quinary_cert(cert_nc)
                        if ok_nc:
                            self_contained_no_cap = True
                            best_excl_cert = cert_nc
                            best_excl_diag = {"verify_msg": msg_nc, **diag_nc}
                            used_capacity = False

                galois_active = any(
                    (c["meta"]["family"] == "delsarte" and c["meta"].get("galois_amgm_floor"))
                    or (c["meta"]["family"] == "integrality" and c["meta"].get("t") == 1)
                    for c in best_excl_cert["active_cuts"]
                )
                if best_excl_M % 5 != 0:
                    inf_ng, _, _ = solve_and_certify_quinary(
                        n, d, best_excl_M, {} if self_contained_no_cap else U_table,
                        use_galois_floor=False, use_1d_sharpen=False,
                        use_capacity=(not self_contained_no_cap), use_subspaces=True,
                        max_rounds=12, time_limit_s=6.0, struct_cache=struct_cache
                    )
                    galois_decisive = (not inf_ng)

            cert_key = f"A5({n},{d})_M{best_excl_M}"
            certs[cert_key] = {
                "n": n, "d": d, "M": best_excl_M, "new_ub": new_ub,
                "brouwer_ub": brw, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                "net_drop_vs_brouwer": brw - new_ub, "net_drop_vs_delsarte": L_floor - new_ub,
                "galois_decisive": galois_decisive,
                "galois_active": galois_active,
                "self_contained_no_cap": self_contained_no_cap,
                "used_capacity": used_capacity,
                "U_table_used": {str(k): v for k, v in U_table.items()},
                "diag": best_excl_diag,
                "cert": best_excl_cert,
            }
            records.append({
                "n": n, "d": d, "M_excluded": best_excl_M, "new_ub": new_ub,
                "brouwer_ub": brw, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                "net_drop_vs_brouwer": brw - new_ub, "net_drop_vs_delsarte": L_floor - new_ub,
                "galois_decisive": galois_decisive,
                "galois_active": galois_active,
                "self_contained_no_cap": self_contained_no_cap,
                "num_active_cuts": 0 if best_excl_cert.get("trivial_capacity") else best_excl_cert["num_active_cuts"],
                "cert_key": cert_key,
            })
        elif best_excl_cert is not None:
            cert_key = f"A5({n},{d})_M{best_excl_M}"
            certs[cert_key] = {
                "n": n, "d": d, "M": best_excl_M, "new_ub": new_ub,
                "brouwer_ub": brw, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                "diag": best_excl_diag, "cert": best_excl_cert,
            }
        elif L_floor > brw:
            inf_d, cert_d, diag_d = test_M(L_floor, max_r=8, tlim=4.0)
            if inf_d and cert_d is not None:
                certs[f"A5({n},{d})_M{L_floor}"] = {
                    "n": n, "d": d, "M": L_floor, "new_ub": L_floor - 1,
                    "brouwer_ub": brw, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                    "diag": diag_d, "cert": cert_d,
                }

        status = (
            f"RECORD! -{brw - new_ub} vs Brw"
            + (" [SELF]" if self_contained_no_cap else " [CAP]")
            + (" [GALOIS-DEC]" if galois_decisive else (" [GALOIS-ACT]" if galois_active else ""))
            if is_record else f"feasible at <= {brw}"
        )
        rows.append({
            "n": n, "d": d, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
            "brouwer_ub": brw, "brouwer_lb": lb, "new_ub": new_ub,
            "M_excluded": best_excl_M,
            "net_drop_vs_delsarte": L_floor - new_ub,
            "net_drop_vs_brouwer": brw - new_ub,
            "record_break": is_record,
            "galois_decisive": galois_decisive,
            "galois_active": galois_active,
            "self_contained_no_cap": self_contained_no_cap,
            "status": status,
        })
        print(
            f"[d={d}] ({n:2d},{d}) | Del={L_star:11.2f} | Brw={brw:8d} | LB={lb:8d} | "
            f"New={new_ub:8d} | vsBrw={brw-new_ub:6d} | {status}",
            flush=True
        )

    return {"d": d, "elapsed": round(time.time() - t_d0, 2), "rows": rows, "certs": certs, "records": records}


def main():
    t0 = time.time()
    out_dir = Path("/workspace/llmwork/bpcp-codes-202612/certificates")
    out_dir.mkdir(parents=True, exist_ok=True)

    print("=== Step 1: Small-sample exact enumeration on F_5^2 and F_5^3 ===", flush=True)
    small_enum = verify_small_enumeration_f5()
    print(json.dumps(small_enum, indent=2), flush=True)

    print("\n=== Step 2: Sanity checks on known quinary codes ===", flush=True)
    sanity = run_sanity_checks()
    print(f"All {len(sanity)}/{len(sanity)} known quinary codes verified LP-feasible.", flush=True)

    print("\n=== Step 3: Parallel quinary sweep A_5(n, d) for n in [6, 11], d in {3, 4, 5} ===", flush=True)
    all_rows = []
    all_certs = {}
    all_records = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=3) as ex:
        futs = {ex.submit(sweep_one_distance_f5, d): d for d in [3, 4, 5]}
        results = {}
        for fut in concurrent.futures.as_completed(futs):
            d = futs[fut]
            results[d] = fut.result()

    for d in [3, 4, 5]:
        r = results[d]
        all_rows.extend(r["rows"])
        all_certs.update(r["certs"])
        all_records.extend(r["records"])

    # Final independent blind re-verification pass over EVERY certificate
    reverify_pass = 0
    for key, entry in all_certs.items():
        ok, msg = independent_verify_quinary_cert(entry["cert"])
        assert ok, f"FINAL BLIND VERIFY FAILED for {key}: {msg}"
        reverify_pass += 1

    payload = {
        "elapsed_sec": round(time.time() - t0, 2),
        "small_enumeration": small_enum,
        "sanity_checks": sanity,
        "num_scanned": len(all_rows),
        "num_verified_certs": len(all_certs),
        "blind_reverify_pass": reverify_pass,
        "num_record_breaks": len(all_records),
        "record_breaks": all_records,
        "summary_table": all_rows,
        "certificates": all_certs,
    }
    out_path = out_dir / "quinary_farkas_certs.json"
    out_path.write_text(json.dumps(payload, indent=2))
    print(f"\n=== QUINARY SWEEP COMPLETE in {payload['elapsed_sec']}s ===", flush=True)
    print(f"Scanned: {len(all_rows)} entries | Record breaks vs Brouwer: {len(all_records)} | Blind-verified certs: {reverify_pass}/{len(all_certs)}", flush=True)
    for rec in all_records:
        print(
            f"  RECORD A_5({rec['n']:2d},{rec['d']}) <= {rec['new_ub']} (Brouwer {rec['brouwer_ub']}, -{rec['net_drop_vs_brouwer']}; "
            f"Delsarte {rec['delsarte_lp']}, -{rec['net_drop_vs_delsarte']}) "
            f"cuts={rec['num_active_cuts']} self={rec['self_contained_no_cap']} galois_dec={rec['galois_decisive']} galois_act={rec['galois_active']}",
            flush=True
        )
    print(f"Saved to {out_path}", flush=True)


if __name__ == "__main__":
    main()
