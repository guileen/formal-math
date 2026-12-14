#!/usr/bin/env python3
"""
Task A (C86D9-20261214-02): Full Sweep of Ternary Codes A_3(n, d) for n in [8, 16], d in {3, 4, 5, 6, 7}
with:
  - Upgraded C99 pricer (greedy + 1-vector basis-swap + single-coordinate mutation hill-climbing)
  - Cascading shortening capacity U_s propagation along ascending n for each d
  - Non-monotonic residue-aware search (exploiting 3 !| M Eisenstein norm floor and rho_t^(3)(M) peaks)
  - Rich structured ternary linear code library (Golay [12,6,6], [11,5,6], [11,6,5], simplex, zero-sum, blocks, etc.)
  - Full Eisenstein & zero-capacity ablation on every record break
  - 100% independent exact fractions.Fraction blind verification
"""
import concurrent.futures
import ctypes
import json
import math
import os
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

os.environ["CUDA_VISIBLE_DEVICES"] = ""

# Load upgraded C99 ternary subspace pricer
_LIB_PATH = Path("/workspace/llmwork/bpcp-codes-202612/c_pricer/libternary_pricer.so")
_LIB = ctypes.CDLL(str(_LIB_PATH))
_LIB.price_f3_subspace.argtypes = [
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
_LIB.price_f3_subspace.restype = ctypes.c_double


# Brouwer published ternary upper bounds table A_3(n, d) (aeb.win.tue.nl/codes/ternary-1.html)
BROUWER_UB = {
    # d = 3
    (3, 3): 3, (4, 3): 9, (5, 3): 18, (6, 3): 38, (7, 3): 111, (8, 3): 333,
    (9, 3): 937, (10, 3): 2808, (11, 3): 7029, (12, 3): 19683,
    (13, 3): 59049, (14, 3): 153527, (15, 3): 434815, (16, 3): 1240029,
    # d = 4
    (4, 4): 3, (5, 4): 6, (6, 4): 18, (7, 4): 33, (8, 4): 99, (9, 4): 297,
    (10, 4): 891, (11, 4): 2561, (12, 4): 6839, (13, 4): 19270,
    (14, 4): 54774, (15, 4): 149585, (16, 4): 424001,
    # d = 5
    (5, 5): 3, (6, 5): 6, (7, 5): 10, (8, 5): 27, (9, 5): 81, (10, 5): 243,
    (11, 5): 729, (12, 5): 1557, (13, 5): 4078, (14, 5): 10624,
    (15, 5): 29213, (16, 5): 77217,
    # d = 6
    (6, 6): 3, (7, 6): 3, (8, 6): 9, (9, 6): 27, (10, 6): 81, (11, 6): 243,
    (12, 6): 729, (13, 6): 1449, (14, 6): 3660, (15, 6): 9904, (16, 6): 27356,
    # d = 7
    (7, 7): 3, (8, 7): 3, (9, 7): 6, (10, 7): 14, (11, 7): 36, (12, 7): 108,
    (13, 7): 324, (14, 7): 805, (15, 7): 2204, (16, 7): 6235,
}

BROUWER_LB = {
    # d = 3
    (7, 3): 99, (8, 3): 252, (9, 3): 729, (10, 3): 2187, (11, 3): 6561, (12, 3): 19683,
    (13, 3): 59049, (14, 3): 118098, (15, 3): 354294, (16, 3): 1062882,
    # d = 4
    (7, 4): 33, (8, 4): 99, (9, 4): 243, (10, 4): 729, (11, 4): 1458, (12, 4): 4374,
    (13, 4): 13122, (14, 4): 27702, (15, 4): 83106, (16, 4): 216513,
    # d = 5
    (8, 5): 27, (9, 5): 81, (10, 5): 243, (11, 5): 729, (12, 5): 729,
    (13, 5): 2187, (14, 5): 6561, (15, 5): 7929, (16, 5): 19683,
    # d = 6
    (8, 6): 9, (9, 6): 27, (10, 6): 81, (11, 6): 243, (12, 6): 729,
    (13, 6): 729, (14, 6): 1458, (15, 6): 3321, (16, 6): 6561,
    # d = 7
    (8, 7): 3, (9, 7): 6, (10, 7): 14, (11, 7): 36, (12, 7): 60,
    (13, 7): 162, (14, 7): 243, (15, 7): 729, (16, 7): 1026,
}


def krawtchouk_ternary(n: int, k: int, i: int) -> int:
    total = 0
    for j in range(min(k, i) + 1):
        if k - j <= n - i:
            sign = -1 if (j % 2 == 1) else 1
            total += sign * (2 ** (k - j)) * math.comb(i, j) * math.comb(n - i, k - j)
    return total


def rho3(t: int, M: int) -> int:
    q = 3 ** t
    r = M % q
    return r * (q - r)


def capacity_rhs_3(s: int, M: int, U_s: int) -> int:
    if M > (3 ** s) * U_s:
        return -1
    Q, R = divmod(M, U_s)
    return (3 ** s) * (Q * U_s * U_s + R * R) - M * M


def span_and_omega_f3(basis: list[list[int]]) -> tuple[int, dict[int, int]]:
    if not basis:
        return 1, {}
    n = len(basis[0])
    span = [tuple([0] * n)]
    for b in basis:
        new_elems = []
        for u in span:
            new_elems.append(tuple((u[j] + b[j]) % 3 for j in range(n)))
            new_elems.append(tuple((u[j] + 2 * b[j]) % 3 for j in range(n)))
        span.extend(new_elems)
    uniq = set(span)
    omega = {}
    for u in uniq:
        w = sum(1 for x in u if x != 0)
        if w > 0:
            omega[w] = omega.get(w, 0) + 1
    return len(uniq), omega


def classic_delsarte_ternary(n: int, d: int) -> float:
    vi = list(range(d, n + 1))
    A_ub = [[-float(krawtchouk_ternary(n, k, i)) for i in vi] for k in range(1, n + 1)]
    b_ub = [float(krawtchouk_ternary(n, k, 0)) for k in range(1, n + 1)]
    res = linprog([-1.0] * len(vi), A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)] * len(vi), method="highs")
    assert res.success
    return 1.0 - float(res.fun)


def structured_ternary_subspaces(n: int) -> list[tuple[str, int, list[list[int]]]]:
    """Rich library of structured linear subspaces W subset F_3^n."""
    subs = []
    # 1. Zero-sum subspaces of dim t on t+1 coords
    for t in range(2, min(7, n)):
        basis = []
        for j in range(1, t + 1):
            v = [0] * n
            v[0] = 1
            v[j] = 2
            basis.append(v)
        subs.append((f"zerosum_t{t}", t, basis))

    # 2. Ternary simplex [4, 2, 3]_3 and replications
    g4_2 = [[1, 0, 1, 1], [0, 1, 1, 2]]
    for rep in range(1, (n // 4) + 1):
        b0 = g4_2[0] * rep + [0] * (n - 4 * rep)
        b1 = g4_2[1] * rep + [0] * (n - 4 * rep)
        subs.append((f"simplex4_rep{rep}_t2", 2, [b0, b1]))
    # Direct sum of two [4,2,3]_3 -> [8,4,3]_3
    if n >= 8:
        b = [
            g4_2[0] + [0] * (n - 4),
            g4_2[1] + [0] * (n - 4),
            [0] * 4 + g4_2[0] + [0] * (n - 8),
            [0] * 4 + g4_2[1] + [0] * (n - 8),
        ]
        subs.append(("simplex4_sum2_t4", 4, b))

    # 3. Ternary [8, 4, 4]_3 (from [12, 6, 6]_3 shortened/punctured or direct construction)
    if n >= 8:
        # [8,4,4]_3 optimal self-orthogonal-like: [I_4 | P4] with P4 = [[0,1,1,1],[1,0,1,2],[1,2,0,1],[1,1,2,0]]
        P4 = [[0, 1, 1, 1], [1, 0, 1, 2], [1, 2, 0, 1], [1, 1, 2, 0]]
        b8 = []
        for r in range(4):
            v = [0] * n
            v[r] = 1
            for c in range(4):
                v[4 + c] = P4[r][c]
            b8.append(v)
        subs.append(("opt8_4_4_t4", 4, b8))
        subs.append(("opt8_4_4_sub3", 3, b8[:3]))

    # 4. Ternary [10, 4, 6]_3 and [9, 3, 6]_3 (quadratic residue / ovoid)
    if n >= 10:
        # Generator of [10, 4, 6]_3? Actually take extended Golay [12,6,6]_3 shortened twice -> [10, 4, 6]_3!
        qr_row = [0, 1, 2, 2, 1]
        P = [[0, 1, 1, 1, 1, 1]]
        for r in range(5):
            P.append([1] + [qr_row[(c - r) % 5] for c in range(5)])
        # Shorten cols 0 and 1: rows 2..5 of [I_6 | P] dropping cols 0,1 -> [10, 4, 6]_3!
        b10 = []
        for r in range(2, 6):
            v = [0] * n
            v[r - 2] = 1
            for c in range(6):
                v[4 + c] = P[r][c]
            b10.append(v)
        subs.append(("golay10_t4", 4, b10))
        subs.append(("golay10_sub3", 3, b10[:3]))

    # 5. Ternary Golay [11, 5, 6]_3, punctured Golay [11, 6, 5]_3, extended Golay [12, 6, 6]_3
    if n >= 11:
        qr_row = [0, 1, 2, 2, 1]
        P = [[0, 1, 1, 1, 1, 1]]
        for r in range(5):
            P.append([1] + [qr_row[(c - r) % 5] for c in range(5)])
        # Shortened Golay [11, 5, 6]_3
        basis_g11 = []
        for r in range(1, 6):
            v = [0] * n
            v[r - 1] = 1
            for c in range(6):
                v[5 + c] = P[r][c]
            basis_g11.append(v)
        subs.append(("golay11_t5", 5, basis_g11))
        subs.append(("golay11_sub4", 4, basis_g11[:4]))

        # Punctured Golay [11, 6, 5]_3 (drop last coordinate of [12,6,6]_3)
        basis_pg11 = []
        for r in range(6):
            v = [0] * n
            v[r] = 1
            for c in range(5):
                v[6 + c] = P[r][c]
            basis_pg11.append(v)
        subs.append(("pgolay11_t6", 6, basis_pg11))

        if n >= 12:
            basis_g12 = []
            for r in range(6):
                v = [0] * n
                v[r] = 1
                for c in range(6):
                    v[6 + c] = P[r][c]
                basis_g12.append(v)
            subs.append(("golay12_t6", 6, basis_g12))
            subs.append(("golay12_sub5", 5, basis_g12[:5]))
            subs.append(("golay12_sub4", 4, basis_g12[:4]))

    # 6. Ternary simplex [13, 3, 9]_3 and [13, 4, 8]_3-like extensions
    if n >= 13:
        cols = []
        for a in (0, 1, 2):
            for b in (0, 1, 2):
                for c in (0, 1, 2):
                    if (a, b, c) == (0, 0, 0):
                        continue
                    first = a if a != 0 else (b if b != 0 else c)
                    if first == 1:
                        cols.append((a, b, c))
        basis_s13 = [[cols[j][r] for j in range(13)] + [0] * (n - 13) for r in range(3)]
        subs.append(("simplex13_t3", 3, basis_s13))
        # Add all-ones vector to [13,3,9]_3 -> [13,4,6]_3
        all1 = [1] * 13 + [0] * (n - 13)
        subs.append(("simplex13_plus1_t4", 4, basis_s13 + [all1]))
        # [14, 4, 9]_3-like via adding col (0,0,0,1)
        if n >= 14:
            # Cyclic quadratic residue code [13, 6, 6]_3: g(x) = x^7 + ... wait use circulant of QR mod 13
            # QR mod 13 = {1, 3, 4, 9, 10, 12}
            qr13 = {1, 3, 4, 9, 10, 12}
            nqr13 = {2, 5, 6, 7, 8, 11}
            row0 = [1] + [1 if j in qr13 else 2 for j in range(1, 13)]
            # Wait: check rank of cyclic shifts of [0, +1 on QR, -1 on NQR]
            v0 = [0] + [1 if j in qr13 else 2 for j in range(1, 13)]
            b_qr13 = [[v0[(j - r) % 13] for j in range(13)] + [0] * (n - 13) for r in range(6)]
            subs.append(("qr13_t6", 6, b_qr13))

    # 7. Disjoint blocks of weight w = 2, 3, 4
    for w in (2, 3, 4):
        for t in range(2, min(7, n // w + 1)):
            basis = []
            for j in range(t):
                v = [0] * n
                for k in range(w):
                    v[j * w + k] = 1
                basis.append(v)
            subs.append((f"block_w{w}_t{t}", t, basis))

    return subs


def call_c_pricer(n: int, dim: int, cost_dict: dict[int, float], good_weights: list[int],
                  n_trials: int, n_cand: int, seed: int) -> tuple[float, list[list[int]]]:
    cost_arr = (ctypes.c_double * (n + 1))()
    cost_arr[0] = 0.0
    for k in range(1, n + 1):
        cost_arr[k] = float(cost_dict.get(k, 0.0))
    gw_arr = (ctypes.c_int * max(1, len(good_weights)))()
    for i, w in enumerate(good_weights):
        gw_arr[i] = int(w)
    out_basis = (ctypes.c_uint8 * (dim * n))()
    val = _LIB.price_f3_subspace(
        n, dim, cost_arr, gw_arr, len(good_weights), n_trials, n_cand, seed, out_basis
    )
    if val >= 1e299:
        return val, []
    basis = [[int(out_basis[r * n + c]) for c in range(n)] for r in range(dim)]
    return float(val), basis


def solve_and_certify_ternary(
    n: int,
    d: int,
    M: int,
    U_table: dict[int, int],
    use_eisenstein: bool = True,
    use_capacity: bool = True,
    use_subspaces: bool = True,
    max_rounds: int = 12,
    time_limit_s: float = 7.0,
    struct_cache=None,
):
    t0 = time.time()
    var_indices = list(range(d, n + 1))
    K = {k: {i: krawtchouk_ternary(n, k, i) for i in [0] + var_indices} for k in range(n + 1)}
    denom_k = {k: (2 ** k) * math.comb(n, k) for k in range(n + 1)}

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
        rho = rho3(t, M)
        scale = (3 ** t) * M
        row = [-Fraction(scale * omega_V.get(j, 0), denom_k[j]) for j in var_indices]
        rhs = Fraction(scale - (M * M + rho))
        add_raw_cut(name, row, rhs, "primal_integrality", None, Fraction(rho), {
            "family": "primal_integrality", "t": t, "r": n - t,
            "basis_V": basis_V, "omega_V": omega_V
        })

    # 1. Delsarte + Eisenstein Z[zeta_3] norm floor when 3 !| M
    for k in range(1, n + 1):
        lb = Fraction(denom_k[k]) if (use_eisenstein and (M % 3 != 0)) else Fraction(0)
        add_Y_lower(f"delsarte_k{k}", {k: Fraction(1)}, lb,
                    {"family": "delsarte", "k": k, "eisenstein_floor": (use_eisenstein and (M % 3 != 0))})

    # 2. Shortening capacity inequalities
    if use_capacity:
        for s, U_s in sorted(U_table.items()):
            if s >= n:
                continue
            ub = capacity_rhs_3(s, M, U_s)
            if ub < 0:
                return True, {
                    "scheme": "ternary_hamming", "n": n, "d": d, "M": M,
                    "trivial_capacity": True, "s": s, "U_s": U_s
                }, {"elapsed": time.time() - t0, "round": -1}
            coeffs_k = {k: Fraction(math.comb(s, k), math.comb(n, k)) for k in range(1, s + 1)}
            add_Y_upper(f"cap_s{s}_U{U_s}", coeffs_k, Fraction(ub), {"family": "capacity", "s": s, "U_s": U_s})

    # 3. Coordinate + structured subspace integrality cuts
    seen_dual = set()
    seen_primal = set()
    if use_subspaces:
        for t in range(1, n):
            rho = rho3(t, M)
            if rho == 0:
                continue
            r = n - t
            basis_V = [[1 if j == idx else 0 for j in range(n)] for idx in range(r)]
            omega_V = {j: (2 ** j) * math.comb(r, j) for j in range(1, r + 1)}
            add_primal_integrality(f"coord_int_t{t}", t, basis_V, omega_V)
            seen_primal.add((r, tuple(sorted(omega_V.items()))))

        if struct_cache is None:
            struct_list = []
            for sname, t, basis in structured_ternary_subspaces(n):
                sz, omega = span_and_omega_f3(basis)
                if sz == 3 ** t:
                    struct_list.append((sname, t, basis, omega))
        else:
            struct_list = struct_cache

        for sname, t, basis, omega in struct_list:
            rho = rho3(t, M)
            if rho > 0:
                key = (t, tuple(sorted(omega.items())))
                if key not in seen_dual:
                    seen_dual.add(key)
                    coeffs_k = {k: Fraction(cnt, denom_k[k]) for k, cnt in omega.items()}
                    add_Y_lower(f"struct_{sname}", coeffs_k, Fraction(rho),
                                {"family": "integrality", "t": t, "basis": basis, "omega": omega})
            t_dual = n - t
            if t_dual >= 1:
                rho_d = rho3(t_dual, M)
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
                            "scheme": "ternary_hamming",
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
        good_c = order_c[:min(8, n)]
        good_p = [w for w in range(1, n + 1) if p_w[w] < 1e-9]
        if not good_p:
            good_p = sorted(range(1, n + 1), key=lambda k: p_w[k])[:min(6, n)]

        added = 0
        # Dual C99 pricing: t = 2..min(6, n-1) (plus t=7 if n >= 12 and time allows)
        max_t_dual = min(7 if n >= 12 else 6, n - 1)
        for t in range(2, max_t_dual + 1):
            rho = rho3(t, M)
            if rho == 0:
                continue
            n_trials = 50 if t <= 4 else (30 if t == 5 else (14 if t == 6 else 6))
            n_cand = 50 if t <= 4 else (35 if t == 5 else (20 if t == 6 else 14))
            reps = 2 if t <= 5 else 1
            for rep in range(reps):
                val, basis = call_c_pricer(n, t, c_w, good_c, n_trials, n_cand,
                                           seed=100000 * (rnd + 1) + 1000 * t + rep + 17)
                if not basis:
                    continue
                if val < rho * (1.0 - 1e-6):
                    sz, om = span_and_omega_f3(basis)
                    if sz != 3 ** t:
                        continue
                    key = (t, tuple(sorted(om.items())))
                    if key not in seen_dual:
                        seen_dual.add(key)
                        coeffs_k = {k: Fraction(cnt, denom_k[k]) for k, cnt in om.items()}
                        add_Y_lower(f"c_dual_t{t}_r{rnd}_{rep}", coeffs_k, Fraction(rho),
                                    {"family": "integrality", "t": t, "basis": basis, "omega": om})
                        added += 1

        # Primal C99 pricing: r = 1..min(6, n-1)
        max_r_primal = min(6, n - 1)
        for r in range(1, max_r_primal + 1):
            t = n - r
            rho = rho3(t, M)
            target = (M * M + rho) / ((3 ** t) * M) - 1.0
            if target <= 1e-9:
                continue
            n_trials = 50 if r <= 4 else (30 if r == 5 else 14)
            n_cand = 50 if r <= 4 else (35 if r == 5 else 20)
            reps = 2 if r <= 5 else 1
            for rep in range(reps):
                val, basis = call_c_pricer(n, r, p_w, good_p, n_trials, n_cand,
                                           seed=500000 * (rnd + 1) + 1000 * r + rep + 31)
                if not basis:
                    continue
                if val < target * (1.0 - 1e-6):
                    sz, om = span_and_omega_f3(basis)
                    if sz != 3 ** r:
                        continue
                    key = (r, tuple(sorted(om.items())))
                    if key not in seen_primal:
                        seen_primal.add(key)
                        add_primal_integrality(f"c_primal_t{t}_r{rnd}_{rep}", t, basis, om)
                        added += 1

        if added == 0:
            break

    return False, None, {"round": rnd, "z_opt": z_opt, "elapsed": time.time() - t0, "total_cuts": len(cuts)}


def independent_verify_ternary_cert(cert: dict) -> tuple[bool, str]:
    """100% independent blind verification using ONLY exact integer & Fraction arithmetic."""
    if cert.get("trivial_capacity"):
        s, U_s, M = cert["s"], cert["U_s"], cert["M"]
        if M > (3 ** s) * U_s:
            return True, f"VERIFIED TRIVIAL CAPACITY: M={M} > 3^{s} * {U_s}"
        return False, "invalid trivial capacity"

    n = cert["n"]
    d = cert["d"]
    M = cert["M"]
    var_indices = list(range(d, n + 1))
    if var_indices != cert["var_indices"]:
        return False, "var_indices mismatch"

    K = {k: {i: krawtchouk_ternary(n, k, i) for i in [0] + var_indices} for k in range(n + 1)}
    denom_k = {k: (2 ** k) * math.comb(n, k) for k in range(n + 1)}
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
            expected_lb = Fraction(denom_k[k]) if (M % 3 != 0) else Fraction(0)
            if coeffs_k != {k: Fraction(1)} or bound > expected_lb:
                return False, f"invalid delsarte/eisenstein cut {term['name']}"
            for idx, i in enumerate(var_indices):
                col_sums[idx] += u * (-M * K[k][i])
            rhs_sum += u * (M * K[k][0] - bound)
        elif fam == "capacity":
            s = meta["s"]
            U_s = meta["U_s"]
            coeffs_k = {int(kk): Fraction(v[0], v[1]) for kk, v in term["coeffs_k"].items()}
            expected_ub = Fraction(capacity_rhs_3(s, M, U_s))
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
            if len(basis) != t or any(len(v) != n or any(x not in (0, 1, 2) for x in v) for v in basis):
                return False, f"invalid basis shape in {term['name']}"
            sz, omega = span_and_omega_f3(basis)
            if sz != 3 ** t:
                return False, f"basis not linearly independent over F_3 in {term['name']}"
            coeffs_k = {int(kk): Fraction(v[0], v[1]) for kk, v in term["coeffs_k"].items()}
            expected_coeffs = {k: Fraction(cnt, denom_k[k]) for k, cnt in omega.items()}
            expected_lb = Fraction(rho3(t, M))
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
            if len(basis_V) != r or any(len(v) != n or any(x not in (0, 1, 2) for x in v) for v in basis_V):
                return False, f"invalid basis_V shape in {term['name']}"
            sz, omega_V = span_and_omega_f3(basis_V)
            if sz != 3 ** r:
                return False, f"basis_V not linearly independent over F_3 in {term['name']}"
            expected_lb = Fraction(rho3(t, M))
            if bound > expected_lb:
                return False, f"invalid primal_integrality bound in {term['name']}"
            scale = (3 ** t) * M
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


def sweep_one_distance(d: int) -> dict:
    """Sweep n = 8..16 for a fixed distance d with live cascading U_s."""
    t_d0 = time.time()
    best_ub = {k: v for k, v in BROUWER_UB.items() if k[1] == d}
    rows = []
    certs = {}
    records = []

    for n in range(8, 17):
        L_star = classic_delsarte_ternary(n, d)
        L_floor = int(math.floor(L_star + 1e-9))
        brw = BROUWER_UB[(n, d)]
        lb = BROUWER_LB[(n, d)]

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

        # Precompute structured subspaces for n once
        struct_cache = []
        for sname, t, basis in structured_ternary_subspaces(n):
            sz, omega = span_and_omega_f3(basis)
            if sz == 3 ** t:
                struct_cache.append((sname, t, basis, omega))

        # Check trivial shortening upper bound from cascaded U_s
        trivial_ub = brw
        trivial_cert = None
        for s, U_s in sorted(U_table.items()):
            cap_bound = (3 ** s) * U_s
            if cap_bound < trivial_ub:
                trivial_ub = cap_bound
                trivial_cert = {
                    "scheme": "ternary_hamming", "n": n, "d": d, "M": cap_bound + 1,
                    "trivial_capacity": True, "s": s, "U_s": U_s
                }

        start_M = min(L_floor, trivial_ub)
        cache_test = {}

        def test_M(M_cand: int, max_r: int = 10, tlim: float = 5.5):
            if M_cand <= lb:
                return False, None, {"skipped": "le_lb"}
            if M_cand in cache_test:
                return cache_test[M_cand]
            inf, cert, diag = solve_and_certify_ternary(
                n, d, M_cand, U_table,
                use_eisenstein=True, use_capacity=True, use_subspaces=True,
                max_rounds=max_r, time_limit_s=tlim, struct_cache=struct_cache
            )
            if inf and cert is not None:
                ok, msg = independent_verify_ternary_cert(cert)
                assert ok, f"Verification FAILED for ({n},{d}) M={M_cand}: {msg}"
                res_tup = (True, cert, {"verify_msg": msg, **diag})
            else:
                res_tup = (False, None, diag)
            cache_test[M_cand] = res_tup
            return res_tup

        best_excl_M = (trivial_ub + 1) if trivial_cert is not None else None
        best_excl_cert = trivial_cert
        best_excl_diag = {"verify_msg": f"VERIFIED TRIVIAL CAPACITY"} if trivial_cert is not None else None

        # Step 1: Initial residue-aware probe at start_M, start_M-1, start_M-2
        initial_probes = [start_M, start_M - 1, start_M - 2]
        # Also add up to 4 residue-peak probes below start_M (e.g., maximizing rho_t for t=4,5,6 with 3 !| M)
        window_hi = start_M - 3
        window_lo = max(lb + 1, start_M - min(120, max(20, (start_M - lb) // 8)))
        if window_hi >= window_lo:
            for t_pk in (4, 5, 6):
                q_t = 3 ** t_pk
                # Find M in [window_lo, window_hi] closest to q_t/2 mod q_t with M % 3 != 0
                best_cand = None
                best_score = -1
                for cand in range(window_hi, max(window_lo - 1, window_hi - q_t), -1):
                    if cand % 3 == 0:
                        continue
                    sc = rho3(t_pk, cand)
                    if sc > best_score:
                        best_score = sc
                        best_cand = cand
                if best_cand is not None and best_cand not in initial_probes:
                    initial_probes.append(best_cand)

        for mc in initial_probes:
            if best_excl_M is not None and mc >= best_excl_M:
                continue
            inf, cert, diag = test_M(mc, max_r=10, tlim=5.0)
            if inf and cert is not None:
                if best_excl_M is None or mc < best_excl_M:
                    best_excl_M = mc
                    best_excl_cert = cert
                    best_excl_diag = diag

        # Step 2: If we found an excluded M, push it as low as possible!
        if best_excl_M is not None:
            # Exponential step-down from best_excl_M
            step = 1
            lo_feas = lb
            hi_excl = best_excl_M
            while hi_excl - step > lb:
                cand = hi_excl - step
                # Prefer non-multiple of 3 when stepping down
                if cand % 3 == 0 and cand - 1 > lb:
                    cand -= 1
                inf, cert, diag = test_M(cand, max_r=9, tlim=4.5)
                if inf and cert is not None:
                    hi_excl = cand
                    best_excl_M = cand
                    best_excl_cert = cert
                    best_excl_diag = diag
                    step = min(step * 2, max(16, (hi_excl - lb) // 4))
                else:
                    # Also try cand + 1 or cand - 1 in case of residue sensitivity
                    alt = cand - 1 if (cand - 1) % 3 != 0 else cand - 2
                    if alt > lb and alt < hi_excl and step >= 4:
                        inf_a, cert_a, diag_a = test_M(alt, max_r=8, tlim=3.5)
                        if inf_a and cert_a is not None:
                            hi_excl = alt
                            best_excl_M = alt
                            best_excl_cert = cert_a
                            best_excl_diag = diag_a
                            step = min(step * 2, max(16, (hi_excl - lb) // 4))
                            continue
                    lo_feas = max(lo_feas, cand)
                    break

            # Binary search between lo_feas and hi_excl
            for _ in range(12):
                if hi_excl - lo_feas <= 4:
                    break
                mid = (lo_feas + hi_excl) // 2
                if mid % 3 == 0 and mid - 1 > lo_feas:
                    mid -= 1
                inf, cert, diag = test_M(mid, max_r=9, tlim=4.5)
                if inf and cert is not None:
                    hi_excl = mid
                    if mid < best_excl_M:
                        best_excl_M = mid
                        best_excl_cert = cert
                        best_excl_diag = diag
                else:
                    lo_feas = mid

            # Fine local sweep below best_excl_M (up to 12 integers down to catch residue peaks!)
            fine_stop = max(lb + 1, best_excl_M - 12)
            for mc in range(best_excl_M - 1, fine_stop - 1, -1):
                inf, cert, diag = test_M(mc, max_r=10, tlim=4.5)
                if inf and cert is not None:
                    if mc < best_excl_M:
                        best_excl_M = mc
                        best_excl_cert = cert
                        best_excl_diag = diag

        new_ub = (best_excl_M - 1) if best_excl_M is not None else brw
        is_record = new_ub < brw

        # Update cascading U_s table immediately!
        if is_record:
            best_ub[(n, d)] = new_ub

        # Run ablations on record breaks!
        eisenstein_decisive = False
        self_contained_no_cap = False
        used_capacity = False
        if is_record and best_excl_cert is not None:
            if best_excl_cert.get("trivial_capacity"):
                used_capacity = True
                self_contained_no_cap = False
                eisenstein_decisive = False
            else:
                used_capacity = any(c["meta"]["family"] == "capacity" for c in best_excl_cert["active_cuts"])
                # Check Eisenstein ablation (only meaningful if 3 !| best_excl_M)
                if best_excl_M % 3 != 0:
                    inf_ne, _, _ = solve_and_certify_ternary(
                        n, d, best_excl_M, U_table,
                        use_eisenstein=False, use_capacity=True, use_subspaces=True,
                        max_rounds=12, time_limit_s=6.0, struct_cache=struct_cache
                    )
                    eisenstein_decisive = (not inf_ne)
                # Check zero-capacity self-contained ablation
                if not used_capacity:
                    self_contained_no_cap = True
                else:
                    inf_nc, cert_nc, diag_nc = solve_and_certify_ternary(
                        n, d, best_excl_M, {},
                        use_eisenstein=True, use_capacity=False, use_subspaces=True,
                        max_rounds=12, time_limit_s=6.0, struct_cache=struct_cache
                    )
                    if inf_nc and cert_nc is not None:
                        ok_nc, msg_nc = independent_verify_ternary_cert(cert_nc)
                        if ok_nc:
                            self_contained_no_cap = True
                            # Prefer self-contained cert if it achieves the exact same M!
                            best_excl_cert = cert_nc
                            best_excl_diag = {"verify_msg": msg_nc, **diag_nc}
                            used_capacity = False

            cert_key = f"A3({n},{d})_M{best_excl_M}"
            certs[cert_key] = {
                "n": n, "d": d, "M": best_excl_M, "new_ub": new_ub,
                "brouwer_ub": brw, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                "net_drop_vs_brouwer": brw - new_ub, "net_drop_vs_delsarte": L_floor - new_ub,
                "eisenstein_decisive": eisenstein_decisive,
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
                "eisenstein_decisive": eisenstein_decisive,
                "self_contained_no_cap": self_contained_no_cap,
                "num_active_cuts": 0 if best_excl_cert.get("trivial_capacity") else best_excl_cert["num_active_cuts"],
                "cert_key": cert_key,
            })
        elif best_excl_cert is not None:
            cert_key = f"A3({n},{d})_M{best_excl_M}"
            certs[cert_key] = {
                "n": n, "d": d, "M": best_excl_M, "new_ub": new_ub,
                "brouwer_ub": brw, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                "diag": best_excl_diag, "cert": best_excl_cert,
            }
        else:
            # Check if we at least beat Delsarte floor if L_floor > brw
            if L_floor > brw:
                inf_d, cert_d, diag_d = test_M(L_floor, max_r=8, tlim=3.5)
                if inf_d and cert_d is not None:
                    certs[f"A3({n},{d})_M{L_floor}"] = {
                        "n": n, "d": d, "M": L_floor, "new_ub": L_floor - 1,
                        "brouwer_ub": brw, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
                        "diag": diag_d, "cert": cert_d,
                    }

        status = (
            f"RECORD! -{brw - new_ub} vs Brw"
            + (" [SELF]" if self_contained_no_cap else " [CAP]")
            + (" [EIS]" if eisenstein_decisive else "")
            if is_record else f"feasible at <= {brw}"
        )
        rows.append({
            "n": n, "d": d, "delsarte_lp": round(L_star, 4), "delsarte_floor": L_floor,
            "brouwer_ub": brw, "brouwer_lb": lb, "new_ub": new_ub,
            "M_excluded": best_excl_M,
            "net_drop_vs_delsarte": L_floor - new_ub,
            "net_drop_vs_brouwer": brw - new_ub,
            "record_break": is_record,
            "eisenstein_decisive": eisenstein_decisive,
            "self_contained_no_cap": self_contained_no_cap,
            "status": status,
        })
        print(
            f"[d={d}] ({n:2d},{d}) | Del={L_star:10.2f} | Brw={brw:8d} | LB={lb:8d} | "
            f"New={new_ub:8d} | vsBrw={brw-new_ub:5d} | {status}",
            flush=True
        )

    return {"d": d, "elapsed": round(time.time() - t_d0, 2), "rows": rows, "certs": certs, "records": records}


def main():
    t0 = time.time()
    out_dir = Path("/workspace/llmwork/bpcp-codes-202612/certificates")
    out_dir.mkdir(parents=True, exist_ok=True)

    all_rows = []
    all_certs = {}
    all_records = []

    print("Launching parallel ternary full sweep for d in {3, 4, 5, 6, 7}, n in [8, 16]...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=5) as ex:
        futs = {ex.submit(sweep_one_distance, d): d for d in [3, 4, 5, 6, 7]}
        results = {}
        for fut in concurrent.futures.as_completed(futs):
            d = futs[fut]
            results[d] = fut.result()

    for d in [3, 4, 5, 6, 7]:
        r = results[d]
        all_rows.extend(r["rows"])
        all_certs.update(r["certs"])
        all_records.extend(r["records"])

    # Independent re-verification pass over EVERY certificate in all_certs!
    reverify_pass = 0
    for key, entry in all_certs.items():
        ok, msg = independent_verify_ternary_cert(entry["cert"])
        assert ok, f"FINAL BLIND VERIFY FAILED for {key}: {msg}"
        reverify_pass += 1

    payload = {
        "elapsed_sec": round(time.time() - t0, 2),
        "num_scanned": len(all_rows),
        "num_verified_certs": len(all_certs),
        "blind_reverify_pass": reverify_pass,
        "num_record_breaks": len(all_records),
        "record_breaks": all_records,
        "summary_table": all_rows,
        "certificates": all_certs,
    }
    out_path = out_dir / "ternary_full_sweep_certs.json"
    out_path.write_text(json.dumps(payload, indent=2))
    print(f"\n=== TERNARY FULL SWEEP COMPLETE in {payload['elapsed_sec']}s ===", flush=True)
    print(f"Scanned: {len(all_rows)} entries | Record breaks vs Brouwer: {len(all_records)} | Blind-verified certs: {reverify_pass}/{len(all_certs)}", flush=True)
    for rec in all_records:
        print(
            f"  RECORD A_3({rec['n']:2d},{rec['d']}) <= {rec['new_ub']} (Brouwer {rec['brouwer_ub']}, -{rec['net_drop_vs_brouwer']}; "
            f"Delsarte {rec['delsarte_lp']}, -{rec['net_drop_vs_delsarte']}) "
            f"cuts={rec['num_active_cuts']} self={rec['self_contained_no_cap']} eis={rec['eisenstein_decisive']}",
            flush=True
        )
    print(f"Saved to {out_path}", flush=True)


if __name__ == "__main__":
    main()
