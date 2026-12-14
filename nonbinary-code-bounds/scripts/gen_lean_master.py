#!/usr/bin/env python3
"""
Generate Bare Lean 4.36.0 Zero-Axiom Master Verification
  lean/qary_farkas_master.lean

Covers:
  1. Algebraic Norm Obstruction Lemmas (proved purely in Bare Lean 4, zero Mathlib, zero Classical.choice):
     - Eisenstein Z[zeta_3] norm identity, non-negativity, and 3 !| M => N == 1 (mod 3) & N >= 1
     - Explicit disproof of 3 | M => 9 | |S_a|^2 via (n0, n1, n2) = (2, 1, 0)
     - Quaternary odd-M parity norm bound: 2 !| S => S^2 == 1 (mod 4) & S^2 >= 1
     - Quintic Z[zeta_5] cyclotomic norm mod-5 identity, Galois-orbit AM-GM bound, and 1-D orbit floor
  2. Exact combinatorial definitions choose, krawtchouk3, krawtchouk4, krawtchouk5 verified by Lean kernel `decide`.
  3. Exact Homogeneous Rational Farkas Refutation Theorems for ALL 31 record-breaking bounds
     (8 ternary + 13 quaternary + 10 quinary records).
"""
import json
import math
from fractions import Fraction
from functools import reduce
from pathlib import Path


def lcm(a: int, b: int) -> int:
    return abs(a * b) // math.gcd(a, b) if a and b else 0


def lcm_list(vals: list[int]) -> int:
    return reduce(lcm, vals, 1)


def gcd_list(vals: list[int]) -> int:
    return reduce(math.gcd, [abs(v) for v in vals if v != 0], 0) or 1


def krawtchouk_q(q: int, n: int, k: int, i: int) -> int:
    total = 0
    for j in range(min(k, i) + 1):
        if k - j <= n - i:
            sign = -1 if (j % 2 == 1) else 1
            total += sign * ((q - 1) ** (k - j)) * math.comb(i, j) * math.comb(n - i, k - j)
    return total


def build_cleared_cuts(q: int, cert: dict):
    """
    Convert each active cut in `cert` into its exact integer-cleared semantic form:
      row_int[idx] * X_{var_indices[idx]} <= rhs_int * S
    Returns list of cut descriptors + compact integer Farkas multipliers (U_ints, V_eq_int, slacks, gap).
    """
    n = cert["n"]
    d = cert["d"]
    M = cert["M"]
    var_indices = cert["var_indices"]
    K = {k: {i: krawtchouk_q(q, n, k, i) for i in [0] + var_indices} for k in range(n + 1)}
    denom_k = {k: ((q - 1) ** k) * math.comb(n, k) for k in range(n + 1)}

    cleared = []
    u_orig_cleared = []

    for term in cert["active_cuts"]:
        u_orig = Fraction(term["multiplier"][0], term["multiplier"][1])
        meta = term["meta"]
        fam = meta["family"]
        bound_frac = Fraction(term["bound"][0], term["bound"][1])
        assert bound_frac.denominator == 1
        bound_int = bound_frac.numerator

        if fam == "delsarte":
            k = meta["k"]
            # Semantic form: Yk k >= bound_int * S  <=>  bound_int * S - Yk k <= 0
            # Yk k = M * (K[k][0]*S + sum K[k][i]*X_i)
            row = [-M * K[k][i] for i in var_indices]
            rhs = M * K[k][0] - bound_int
            scale_D = 1
            cleared.append({
                "kind": "delsarte", "name": term["name"], "k": k, "lb": bound_int,
                "used_ks": [k], "row": row, "rhs": rhs,
            })
            u_orig_cleared.append(u_orig / scale_D)

        elif fam == "capacity":
            s = meta["s"]
            U_s = meta["U_s"]
            # Coeffs: C(s,k)/C(n,k) for k=1..s; clear denominator with L = lcm of C(n,k) / gcd(C(s,k), C(n,k))
            fracs = {k: Fraction(math.comb(s, k), math.comb(n, k)) for k in range(1, s + 1)}
            L = lcm_list([f.denominator for f in fracs.values()])
            c_int = {k: int(f * L) for k, f in fracs.items()}
            # Semantic form: sum c_int[k] * Yk k <= L * bound_int * S
            row = [sum(c_int[k] * M * K[k][i] for k in range(1, s + 1)) for i in var_indices]
            rhs = L * bound_int - sum(c_int[k] * M * K[k][0] for k in range(1, s + 1))
            Q_cap, R_cap = divmod(M, U_s)
            assert (q ** s) * (Q_cap * U_s * U_s + R_cap * R_cap) - M * M == bound_int
            cleared.append({
                "kind": "capacity", "name": term["name"], "s": s, "U_s": U_s,
                "Q_cap": Q_cap, "R_cap": R_cap, "L": L, "ub": bound_int,
                "c_int": c_int, "used_ks": list(range(1, s + 1)), "row": row, "rhs": rhs,
            })
            u_orig_cleared.append(u_orig / L)

        elif fam == "integrality":
            # Dual subspace integrality: sum omega[k]/denom_k[k] * Yk k >= rho * S
            omega = {int(k): int(v) for k, v in meta["omega"].items()}
            fracs = {k: Fraction(cnt, denom_k[k]) for k, cnt in omega.items()}
            L = lcm_list([f.denominator for f in fracs.values()])
            c_int = {k: int(f * L) for k, f in fracs.items()}
            ord_sub = (q ** meta["t"]) if q != 4 else (1 << meta["m_f2"])
            assert (M % ord_sub) * (ord_sub - (M % ord_sub)) == bound_int
            row = [-sum(c_int[k] * M * K[k][i] for k in c_int) for i in var_indices]
            rhs = sum(c_int[k] * M * K[k][0] for k in c_int) - L * bound_int
            cleared.append({
                "kind": "integrality", "name": term["name"], "ord_sub": ord_sub,
                "L": L, "rho": bound_int, "c_int": c_int, "used_ks": sorted(c_int.keys()),
                "row": row, "rhs": rhs,
            })
            u_orig_cleared.append(u_orig / L)

        elif fam == "primal_integrality":
            # Primal subspace integrality:
            # ord * M * (S + sum_{j>=d} (omega_V[j]/denom_k[j]) * X_j) >= (M^2 + rho) * S
            omega_V = {int(k): int(v) for k, v in meta["omega_V"].items()}
            ord_sub = (q ** meta["t"]) if q != 4 else (1 << meta["m_dual"])
            assert (M % ord_sub) * (ord_sub - (M % ord_sub)) == bound_int
            fracs = {j: Fraction(omega_V.get(j, 0), denom_k[j]) for j in var_indices if omega_V.get(j, 0) > 0}
            L = lcm_list([f.denominator for f in fracs.values()]) if fracs else 1
            w_int = {j: int(f * L) for j, f in fracs.items()}
            # Cleared semantic form:
            # ord_sub * M * (L * S + sum w_int[j] * X_j) >= L * (M * M + rho) * S
            scale = ord_sub * M
            row = [-scale * w_int.get(j, 0) for j in var_indices]
            rhs = L * (scale - (M * M + bound_int))
            cleared.append({
                "kind": "primal_integrality", "name": term["name"], "ord_sub": ord_sub,
                "L": L, "rho": bound_int, "w_int": w_int, "used_ks": [],
                "row": row, "rhs": rhs,
            })
            u_orig_cleared.append(u_orig / L)
        else:
            raise ValueError(f"Unknown cut family: {fam}")

    # Compress u_orig_cleared into compact exact positive integers U_ints
    max_u = max(u_orig_cleared)
    u_norm = [float(u / max_u) for u in u_orig_cleared]

    best_U = None
    best_V = None
    best_slacks = None
    best_gap = None

    for max_den in [5, 20, 100, 500, 2000, 10000, 100000, 10**7, 10**10, None]:
        if max_den is not None:
            u_try = [Fraction(u).limit_denominator(max_den) for u in u_norm]
        else:
            u_try = list(u_orig_cleared)
        if any(u < 0 for u in u_try):
            continue
        den_lcm = lcm_list([u.denominator for u in u_try if u != 0])
        U_cand = [int(u * den_lcm) for u in u_try]
        g = gcd_list(U_cand)
        U_cand = [u // g for u in U_cand]

        col_sums = [sum(U_cand[j] * cleared[j]["row"][idx] for j in range(len(cleared))) for idx in range(len(var_indices))]
        V_cand = -min(col_sums)
        slacks = [c + V_cand for c in col_sums]
        rhs_tot = sum(U_cand[j] * cleared[j]["rhs"] for j in range(len(cleared))) + V_cand * (M - 1)
        if rhs_tot < 0 and all(s >= 0 for s in slacks):
            g2 = gcd_list(U_cand + [V_cand])
            U_cand = [u // g2 for u in U_cand]
            V_cand //= g2
            slacks = [s // g2 for s in slacks]
            gap = (-rhs_tot) // g2
            best_U, best_V, best_slacks, best_gap = U_cand, V_cand, slacks, gap
            break

    assert best_U is not None, f"Failed to compress Farkas multipliers for q={q} ({n},{d}) M={M}"
    # Filter out any cuts whose compressed multiplier became 0!
    active_idx = [j for j, u in enumerate(best_U) if u > 0]
    cleared = [cleared[j] for j in active_idx]
    best_U = [best_U[j] for j in active_idx]
    return cleared, best_U, best_V, best_slacks, best_gap


def format_linear_sum(terms: list[tuple[int, str]]) -> str:
    """Format a sum of (coeff, expr_str) cleanly in Lean syntax."""
    if not terms:
        return "0"
    parts = []
    for c, expr in terms:
        if c == 1:
            parts.append(expr)
        else:
            parts.append(f"{c} * {expr}")
    return " + ".join(parts)


def generate_master_lean():
    base = Path(__file__).resolve().parent.parent
    t_data = json.loads((base / "certificates/ternary_full_sweep_certs.json").read_text())
    q_data = json.loads((base / "certificates/quaternary_farkas_certs.json").read_text())
    p5_data = json.loads((base / "certificates/quinary_farkas_certs.json").read_text())

    records = []
    for rec in t_data["record_breaks"]:
        key = rec["cert_key"]
        records.append((3, key, t_data["certificates"][key]))
    for rec in q_data["record_breaks"]:
        key = rec["cert_key"]
        records.append((4, key, q_data["certificates"][key]))
    for rec in p5_data["record_breaks"]:
        key = rec["cert_key"]
        records.append((5, key, p5_data["certificates"][key]))

    # Collect all needed (q, n, k, i) Krawtchouk lookup lemmas
    needed_kraw = set()
    prepared = []
    for q, key, entry in records:
        cert = entry["cert"]
        assert not cert.get("trivial_capacity"), f"Unexpected trivial cap in {key}"
        cleared, U_ints, V_eq, slacks, gap = build_cleared_cuts(q, cert)
        n, d, M = cert["n"], cert["d"], cert["M"]
        vi = cert["var_indices"]
        for c in cleared:
            for k in c["used_ks"]:
                for i in [0] + vi:
                    needed_kraw.add((q, n, k, i))
        prepared.append((q, key, entry, cleared, U_ints, V_eq, slacks, gap))

    lines = []
    lines.append("""/-
  ===============================================================================
  Bare Lean 4.36.0 Master Zero-Axiom Formal Verification (q = 3, 4, 5 Non-Binary Codes)
  Author: Lin Gui (guileen@gmail.com) — All 31 Record-Breaking Upper Bounds
  vs. Brouwer's Published Tables (8 Ternary + 13 Quaternary + 10 Quinary)
  ===============================================================================

  ZERO Mathlib, ZERO sorryAx, ZERO custom axioms, ZERO Classical.choice.
  Compiled directly with `/usr/local/bin/lean`.

  Contents:
    Part I   : Algebraic Norm Obstruction Lemmas (11 Theorems)
                 - Eisenstein Z[zeta_3] norm identity, non-negativity, and
                   3 !| M  ==>  N_{Z[zeta_3]}(S_a) == 1 (mod 3)  /\\  N >= 1
                 - Explicit disproof of 3 | M ==> 9 | |S_a|^2 at (2, 1, 0)
                 - Quaternary odd-M parity norm lemma:
                   2 !| S  ==>  S^2 == 1 (mod 4)  /\\  S^2 >= 1
                 - Quintic Z[zeta_5] cyclotomic norm mod-5 identity, Galois-orbit
                   AM-GM algebraic identity, exact 1-D orbit bound >= rho_5(M),
                   5 !| M ==> N == 1 (mod 5) /\\ orbit sum >= 4, and pointwise
                   counterexample |1 + zeta_5^2|^2 < 1 with orbit sum = 6 >= 4
    Part II  : Exact Binomial & Ternary/Quaternary/Quinary Krawtchouk Polynomials
                 (kernel-checked via `decide`)
    Part III : All 8 Ternary Code Record-Breaking Farkas Refutations
    Part IV  : All 13 Quaternary Code Record-Breaking Farkas Refutations
    Part V   : All 10 Quinary Code Record-Breaking Farkas Refutations
    Part VI  : `#print axioms` Audit for Every Theorem (42 Theorems Total)
-/

namespace QaryFarkasMaster

/-! ## Part I: Algebraic Norm Obstruction Lemmas -/

def eisensteinNorm (n0 n1 n2 : Int) : Int :=
  (n0 - n2) * (n0 - n2) - (n0 - n2) * (n1 - n2) + (n1 - n2) * (n1 - n2)

private theorem sq_sub_int (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  have h1 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : b * a = a * b := Int.mul_comm b a
  omega

private theorem prod_sub_int (a b c : Int) : (a - c) * (b - c) = a * b - a * c - b * c + c * c := by
  have h1 : (a - c) * (b - c) = a * b - a * c - (c * b - c * c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : c * b = b * c := Int.mul_comm c b
  omega

theorem eisenstein_norm_eq (n0 n1 n2 : Int) :
    eisensteinNorm n0 n1 n2 =
      (n0 + n1 + n2) * (n0 + n1 + n2) - 3 * (n0 * n1 + n1 * n2 + n2 * n0) := by
  unfold eisensteinNorm
  have h1 := sq_sub_int n0 n2
  have h2 := prod_sub_int n0 n1 n2
  have h3 := sq_sub_int n1 n2
  have h4 : (n0 + n1 + n2) * (n0 + n1 + n2) =
      n0 * n0 + n1 * n1 + n2 * n2 + 2 * (n0 * n1) + 2 * (n1 * n2) + 2 * (n2 * n0) := by
    have e1 : (n0 + n1 + n2) * (n0 + n1 + n2) =
        (n0 * n0 + n0 * n1 + n0 * n2) + (n1 * n0 + n1 * n1 + n1 * n2) + (n2 * n0 + n2 * n1 + n2 * n2) := by
      simp only [Int.add_mul, Int.mul_add]; omega
    have c1 : n1 * n0 = n0 * n1 := Int.mul_comm n1 n0
    have c2 : n2 * n1 = n1 * n2 := Int.mul_comm n2 n1
    have c3 : n0 * n2 = n2 * n0 := Int.mul_comm n0 n2
    omega
  have c3 : n0 * n2 = n2 * n0 := Int.mul_comm n0 n2
  omega

theorem sq_nonneg_int (x : Int) : 0 <= x * x := by
  if h : 0 <= x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 <= -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hn hn

theorem eisenstein_norm_nonneg (n0 n1 n2 : Int) : 0 <= eisensteinNorm n0 n1 n2 := by
  have h2 : 2 * eisensteinNorm n0 n1 n2 =
      (n0 - n1) * (n0 - n1) + (n1 - n2) * (n1 - n2) + (n2 - n0) * (n2 - n0) := by
    unfold eisensteinNorm
    have a1 := sq_sub_int n0 n2
    have a2 := prod_sub_int n0 n1 n2
    have a3 := sq_sub_int n1 n2
    have b1 := sq_sub_int n0 n1
    have b2 := sq_sub_int n1 n2
    have b3 := sq_sub_int n2 n0
    have c3 : n2 * n0 = n0 * n2 := Int.mul_comm n2 n0
    omega
  have s1 := sq_nonneg_int (n0 - n1)
  have s2 := sq_nonneg_int (n1 - n2)
  have s3 := sq_nonneg_int (n2 - n0)
  omega

private theorem sq_linear_mod (a q r : Int) :
    (a * q + r) * (a * q + r) = a * (a * (q * q) + 2 * (q * r)) + r * r := by
  have h1 : (a * q + r) * (a * q + r) = (a * q) * (a * q) + (a * q) * r + (r * (a * q) + r * r) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have h2 : (a * q) * (a * q) = a * (a * (q * q)) := by
    rw [Int.mul_assoc, Int.mul_left_comm q a q, ← Int.mul_assoc]
  have h3 : (a * q) * r = a * (q * r) := Int.mul_assoc a q r
  have h4 : r * (a * q) = a * (q * r) := by rw [Int.mul_comm r (a * q), Int.mul_assoc]
  have h5 : a * (a * (q * q) + 2 * (q * r)) = a * (a * (q * q)) + 2 * (a * (q * r)) := by
    rw [Int.mul_add, Int.mul_left_comm a 2 (q * r)]
  omega

/-- Eisenstein Z[zeta_3] Norm Obstruction: 3 !| M ==> N(S_a) == 1 (mod 3) and N(S_a) >= 1. -/
theorem eisenstein_norm_mod3_and_ge_one (n0 n1 n2 : Int)
    (hndiv : (n0 + n1 + n2) % 3 ≠ 0) :
    eisensteinNorm n0 n1 n2 % 3 = 1 ∧ eisensteinNorm n0 n1 n2 >= 1 := by
  have heq := eisenstein_norm_eq n0 n1 n2
  have hnn := eisenstein_norm_nonneg n0 n1 n2
  have hMmod : (n0 + n1 + n2) % 3 = 1 ∨ (n0 + n1 + n2) % 3 = 2 := by omega
  have hMsq : ((n0 + n1 + n2) * (n0 + n1 + n2)) % 3 = 1 := by
    cases hMmod with
    | inl h1 =>
      have hq : n0 + n1 + n2 = 3 * ((n0 + n1 + n2) / 3) + 1 := by omega
      have hsq : (n0 + n1 + n2) * (n0 + n1 + n2) =
          3 * (3 * (((n0 + n1 + n2) / 3) * ((n0 + n1 + n2) / 3)) + 2 * (((n0 + n1 + n2) / 3) * 1)) + 1 * 1 := by
        conv => lhs; rw [hq]
        exact sq_linear_mod 3 ((n0 + n1 + n2) / 3) 1
      omega
    | inr h2 =>
      have hq : n0 + n1 + n2 = 3 * ((n0 + n1 + n2) / 3) + 2 := by omega
      have hsq : (n0 + n1 + n2) * (n0 + n1 + n2) =
          3 * (3 * (((n0 + n1 + n2) / 3) * ((n0 + n1 + n2) / 3)) + 2 * (((n0 + n1 + n2) / 3) * 2)) + 2 * 2 := by
        conv => lhs; rw [hq]
        exact sq_linear_mod 3 ((n0 + n1 + n2) / 3) 2
      omega
  have hmod : eisensteinNorm n0 n1 n2 % 3 = 1 := by omega
  exact ⟨hmod, by omega⟩

/-- Sharpness boundary when 3 | M: (2, 1, 0) yields N = 3 != 0 (mod 9), refuting 9 | |S_a|^2. -/
theorem eisenstein_mod3_zero_not_div9 :
    (2 + 1 + 0 : Int) % 3 = 0 ∧ eisensteinNorm 2 1 0 = 3 ∧ eisensteinNorm 2 1 0 % 9 ≠ 0 := by
  decide

/-- Quaternary (Z_2^2)^n Odd-M Parity Norm Floor: odd S ==> S^2 == 1 (mod 4) and S^2 >= 1. -/
theorem parity_norm_odd_ge_one (S : Int) (hodd : S % 2 = 1) :
    (S * S) % 4 = 1 ∧ S * S >= 1 := by
  have hnn := sq_nonneg_int S
  have hq : S = 2 * (S / 2) + 1 := by omega
  have hsq : S * S = 2 * (2 * ((S / 2) * (S / 2)) + 2 * ((S / 2) * 1)) + 1 * 1 := by
    conv => lhs; rw [hq]
    exact sq_linear_mod 2 (S / 2) 1
  have h4 : 2 * (2 * ((S / 2) * (S / 2)) + 2 * ((S / 2) * 1)) =
      4 * ((S / 2) * (S / 2) + (S / 2)) := by omega
  have hmod : (S * S) % 4 = 1 := by omega
  exact ⟨hmod, by omega⟩

/-! ### Quintic Z[zeta_5] Cyclotomic Norm & Galois-Orbit AM-GM Lemmas -/

def cyc5A (n0 n1 n2 n3 n4 : Int) : Int :=
  n0 * n0 + n1 * n1 + n2 * n2 + n3 * n3 + n4 * n4

def cyc5B (n0 n1 n2 n3 n4 : Int) : Int :=
  n0 * n1 + n1 * n2 + n2 * n3 + n3 * n4 + n4 * n0

def cyc5C (n0 n1 n2 n3 n4 : Int) : Int :=
  n0 * n2 + n1 * n3 + n2 * n4 + n3 * n0 + n4 * n1

def cyc5Norm (n0 n1 n2 n3 n4 : Int) : Int :=
  (cyc5A n0 n1 n2 n3 n4) * (cyc5A n0 n1 n2 n3 n4)
  - (cyc5A n0 n1 n2 n3 n4) * (cyc5B n0 n1 n2 n3 n4 + cyc5C n0 n1 n2 n3 n4)
  + 3 * ((cyc5B n0 n1 n2 n3 n4) * (cyc5C n0 n1 n2 n3 n4))
  - (cyc5B n0 n1 n2 n3 n4) * (cyc5B n0 n1 n2 n3 n4)
  - (cyc5C n0 n1 n2 n3 n4) * (cyc5C n0 n1 n2 n3 n4)

def cyc5OrbitSum (n0 n1 n2 n3 n4 : Int) : Int :=
  4 * cyc5A n0 n1 n2 n3 n4 - 2 * (cyc5B n0 n1 n2 n3 n4 + cyc5C n0 n1 n2 n3 n4)

private theorem sq_add_int (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  have h1 : (a + b) * (a + b) = (a * a + a * b) + (b * a + b * b) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have h2 : b * a = a * b := Int.mul_comm b a
  omega

private theorem cyc5_Msq_eq (n0 n1 n2 n3 n4 : Int) :
    (n0 + n1 + n2 + n3 + n4) * (n0 + n1 + n2 + n3 + n4) =
      cyc5A n0 n1 n2 n3 n4 + 2 * (cyc5B n0 n1 n2 n3 n4 + cyc5C n0 n1 n2 n3 n4) := by
  unfold cyc5A cyc5B cyc5C
  have h : (n0 + n1 + n2 + n3 + n4) * (n0 + n1 + n2 + n3 + n4) =
      (n0*n0 + n0*n1 + n0*n2 + n0*n3 + n0*n4) +
      (n1*n0 + n1*n1 + n1*n2 + n1*n3 + n1*n4) +
      (n2*n0 + n2*n1 + n2*n2 + n2*n3 + n2*n4) +
      (n3*n0 + n3*n1 + n3*n2 + n3*n3 + n3*n4) +
      (n4*n0 + n4*n1 + n4*n2 + n4*n3 + n4*n4) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have c01 : n1*n0 = n0*n1 := Int.mul_comm _ _
  have c02 : n2*n0 = n0*n2 := Int.mul_comm _ _
  have c03 : n0*n3 = n3*n0 := Int.mul_comm _ _
  have c04 : n0*n4 = n4*n0 := Int.mul_comm _ _
  have c12 : n2*n1 = n1*n2 := Int.mul_comm _ _
  have c13 : n3*n1 = n1*n3 := Int.mul_comm _ _
  have c14 : n1*n4 = n4*n1 := Int.mul_comm _ _
  have c23 : n3*n2 = n2*n3 := Int.mul_comm _ _
  have c24 : n4*n2 = n2*n4 := Int.mul_comm _ _
  have c34 : n4*n3 = n3*n4 := Int.mul_comm _ _
  omega

/-- Quintic cyclotomic norm modulo 5 identity: N_{Q(zeta_5)/Q}(S_a) == M^4 (mod 5). -/
theorem cyc5_norm_mod5_eq (n0 n1 n2 n3 n4 : Int) :
    let M := n0 + n1 + n2 + n3 + n4
    let B := cyc5B n0 n1 n2 n3 n4
    let C := cyc5C n0 n1 n2 n3 n4
    let T := B + C
    cyc5Norm n0 n1 n2 n3 n4 = (M * M) * (M * M) - 5 * ((M * M) * T) + 5 * (T * T) + 5 * (B * C) := by
  dsimp only [cyc5Norm]
  have hM := cyc5_Msq_eq n0 n1 n2 n3 n4
  generalize cyc5A n0 n1 n2 n3 n4 = A at hM ⊢
  generalize cyc5B n0 n1 n2 n3 n4 = B at hM ⊢
  generalize cyc5C n0 n1 n2 n3 n4 = C at hM ⊢
  generalize (n0 + n1 + n2 + n3 + n4) * (n0 + n1 + n2 + n3 + n4) = S at hM ⊢
  have hAeq : A = S - 2 * (B + C) := by omega
  rw [hAeq]
  have e1 := sq_sub_int S (2 * (B + C))
  have e2 : S * (2 * (B + C)) = 2 * (S * (B + C)) := by rw [← Int.mul_assoc, Int.mul_comm S 2, Int.mul_assoc]
  have e3 : (2 * (B + C)) * (2 * (B + C)) = 4 * ((B + C) * (B + C)) := by
    have h : (2 * (B + C)) * (2 * (B + C)) = (2 * 2) * ((B + C) * (B + C)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (B + C) 2 (B + C), ← Int.mul_assoc]
    omega
  have e4 : (S - 2 * (B + C)) * (B + C) = S * (B + C) - 2 * ((B + C) * (B + C)) := by
    rw [Int.sub_mul, Int.mul_assoc]
  have e5 := sq_add_int B C
  omega

/-- Algebraic Galois-Orbit AM-GM identity in Z[zeta_5]: (|S_a|^2 + |S_{2a}|^2)^2 = 4*N(S_a) + 5*(B - C)^2. -/
theorem cyc5_galois_amgm_eq (n0 n1 n2 n3 n4 : Int) :
    let A := cyc5A n0 n1 n2 n3 n4
    let B := cyc5B n0 n1 n2 n3 n4
    let C := cyc5C n0 n1 n2 n3 n4
    (2 * A - B - C) * (2 * A - B - C) = 4 * cyc5Norm n0 n1 n2 n3 n4 + 5 * ((B - C) * (B - C)) := by
  dsimp only [cyc5Norm]
  generalize cyc5A n0 n1 n2 n3 n4 = A
  generalize cyc5B n0 n1 n2 n3 n4 = B
  generalize cyc5C n0 n1 n2 n3 n4 = C
  have h1 : 2 * A - B - C = 2 * A - (B + C) := by omega
  rw [h1]
  have e1 := sq_sub_int (2 * A) (B + C)
  have e2 : (2 * A) * (2 * A) = 4 * (A * A) := by
    have h : (2 * A) * (2 * A) = (2 * 2) * (A * A) := by
      rw [Int.mul_assoc, Int.mul_left_comm A 2 A, ← Int.mul_assoc]
    omega
  have e3 : (2 * A) * (B + C) = 2 * (A * (B + C)) := Int.mul_assoc 2 A (B + C)
  have e4 := sq_add_int B C
  have e5 := sq_sub_int B C
  omega

/-- Exact sum-of-squares form of the quintic Galois-orbit sum sum_{c in F_5^x} |S_{ca}|^2. -/
theorem cyc5_orbit_sum_eq_sos (n0 n1 n2 n3 n4 : Int) :
    cyc5OrbitSum n0 n1 n2 n3 n4 =
      (n0 - n1)*(n0 - n1) + (n0 - n2)*(n0 - n2) + (n0 - n3)*(n0 - n3) + (n0 - n4)*(n0 - n4) +
      (n1 - n2)*(n1 - n2) + (n1 - n3)*(n1 - n3) + (n1 - n4)*(n1 - n4) +
      (n2 - n3)*(n2 - n3) + (n2 - n4)*(n2 - n4) + (n3 - n4)*(n3 - n4) := by
  unfold cyc5OrbitSum cyc5A cyc5B cyc5C
  have s01 := sq_sub_int n0 n1; have s02 := sq_sub_int n0 n2
  have s03 := sq_sub_int n0 n3; have s04 := sq_sub_int n0 n4
  have s12 := sq_sub_int n1 n2; have s13 := sq_sub_int n1 n3
  have s14 := sq_sub_int n1 n4; have s23 := sq_sub_int n2 n3
  have s24 := sq_sub_int n2 n4; have s34 := sq_sub_int n3 n4
  have c03 : n0*n3 = n3*n0 := Int.mul_comm _ _
  have c04 : n0*n4 = n4*n0 := Int.mul_comm _ _
  have c14 : n1*n4 = n4*n1 := Int.mul_comm _ _
  omega

/-- Sharp 1-D quintic orbit cell-integrality lower bound: sum_{c in F_5^x} |S_{ca}|^2 >= rho_5(M) = r(5 - r). -/
theorem cyc5_orbit_sum_ge_rho5 (n0 n1 n2 n3 n4 : Int) :
    let M := n0 + n1 + n2 + n3 + n4
    let r := M % 5
    cyc5OrbitSum n0 n1 n2 n3 n4 >= r * (5 - r) := by
  dsimp only []
  have hMsq := cyc5_Msq_eq n0 n1 n2 n3 n4
  have hOrb5 : cyc5OrbitSum n0 n1 n2 n3 n4 = 5 * cyc5A n0 n1 n2 n3 n4 - (n0 + n1 + n2 + n3 + n4) * (n0 + n1 + n2 + n3 + n4) := by
    unfold cyc5OrbitSum; omega
  have hIntSq : ∀ y : Int, y * y >= y := by
    intro y
    if h : 0 <= y then
      if h0 : y = 0 then rw [h0]; omega
      else
        have h1 : 1 <= y := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left h1 h
        omega
    else
      have hn := sq_nonneg_int y
      omega
  have hMr : n0 + n1 + n2 + n3 + n4 = 5 * ((n0 + n1 + n2 + n3 + n4) / 5) + (n0 + n1 + n2 + n3 + n4) % 5 := by omega
  generalize hq_eq : (n0 + n1 + n2 + n3 + n4) / 5 = q at hMr
  generalize hr_eq : (n0 + n1 + n2 + n3 + n4) % 5 = r at hMr ⊢
  have y0 := hIntSq (n0 - q); have y1 := hIntSq (n1 - q)
  have y2 := hIntSq (n2 - q); have y3 := hIntSq (n3 - q); have y4 := hIntSq (n4 - q)
  have s0 := sq_sub_int n0 q; have s1 := sq_sub_int n1 q
  have s2 := sq_sub_int n2 q; have s3 := sq_sub_int n3 q; have s4 := sq_sub_int n4 q
  have hqM : n0 * q + n1 * q + n2 * q + n3 * q + n4 * q = (n0 + n1 + n2 + n3 + n4) * q := by
    simp only [Int.add_mul]
  have hMq : (n0 + n1 + n2 + n3 + n4) * q = 5 * (q * q) + r * q := by
    rw [hMr, Int.add_mul, Int.mul_assoc]
  have hM2exp : (n0 + n1 + n2 + n3 + n4) * (n0 + n1 + n2 + n3 + n4) = 25 * (q * q) + 10 * (r * q) + r * r := by
    rw [hMr]
    have a := sq_add_int (5 * q) r
    have b : (5 * q) * (5 * q) = 25 * (q * q) := by
      have h : (5 * q) * (5 * q) = (5 * 5) * (q * q) := by
        rw [Int.mul_assoc, Int.mul_left_comm q 5 q, ← Int.mul_assoc]
      omega
    have c : (5 * q) * r = 5 * (r * q) := by rw [Int.mul_assoc, Int.mul_comm q r]
    omega
  have hr5 : r * (5 - r) = 5 * r - r * r := by rw [Int.mul_sub]; omega
  unfold cyc5A at hOrb5
  omega

/-- Quintic Galois-Orbit Norm Obstruction: 5 !| M ==> N(S_a) == 1 (mod 5) and orbit sum >= 4. -/
theorem cyc5_galois_orbit_ge_four (n0 n1 n2 n3 n4 : Int)
    (hndiv : (n0 + n1 + n2 + n3 + n4) % 5 ≠ 0) :
    cyc5Norm n0 n1 n2 n3 n4 % 5 = 1 ∧
    cyc5OrbitSum n0 n1 n2 n3 n4 >= 4 := by
  have hrho := cyc5_orbit_sum_ge_rho5 n0 n1 n2 n3 n4
  have heq := cyc5_norm_mod5_eq n0 n1 n2 n3 n4
  dsimp only [] at hrho heq
  generalize hM_eq : n0 + n1 + n2 + n3 + n4 = M at hndiv hrho heq
  have hrmod : M % 5 = 1 ∨ M % 5 = 2 ∨ M % 5 = 3 ∨ M % 5 = 4 := by omega
  have hOrb4 : cyc5OrbitSum n0 n1 n2 n3 n4 >= 4 := by
    cases hrmod with
    | inl h1 => rw [h1] at hrho; omega
    | inr h234 =>
      cases h234 with
      | inl h2 => rw [h2] at hrho; omega
      | inr h34 =>
        cases h34 with
        | inl h3 => rw [h3] at hrho; omega
        | inr h4 => rw [h4] at hrho; omega
  have hsq_mod : ∀ x : Int, (x * x) % 5 = ((x % 5) * (x % 5)) % 5 := by
    intro x
    have hx : x = 5 * (x / 5) + x % 5 := by omega
    have h1 := sq_add_int (5 * (x / 5)) (x % 5)
    have h2 : (5 * (x / 5)) * (5 * (x / 5)) = 25 * ((x / 5) * (x / 5)) := by
      have h : (5 * (x / 5)) * (5 * (x / 5)) = (5 * 5) * ((x / 5) * (x / 5)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (x / 5) 5 (x / 5), ← Int.mul_assoc]
      omega
    have h3 : (5 * (x / 5)) * (x % 5) = 5 * ((x / 5) * (x % 5)) := Int.mul_assoc 5 (x / 5) (x % 5)
    conv => lhs; rw [hx]
    omega
  have h1 := hsq_mod M
  have h2 := hsq_mod (M * M)
  have hM4mod : ((M * M) * (M * M)) % 5 = 1 := by
    cases hrmod with
    | inl r1 => rw [r1] at h1; rw [h1] at h2; omega
    | inr r234 =>
      cases r234 with
      | inl r2 => rw [r2] at h1; rw [h1] at h2; omega
      | inr r34 =>
        cases r34 with
        | inl r3 => rw [r3] at h1; rw [h1] at h2; omega
        | inr r4 => rw [r4] at h1; rw [h1] at h2; omega
  have hNmod : cyc5Norm n0 n1 n2 n3 n4 % 5 = 1 := by omega
  exact ⟨hNmod, hOrb4⟩

/-- Pointwise counterexample S_a = 1 + zeta_5^2 has |S_a|^2 = (3 - sqrt(5))/2 < 1, yet Galois orbit sum = 6 >= 4. -/
theorem cyc5_pointwise_lt_one_orbit_ge_four :
    (1 + 0 + 1 + 0 + 0 : Int) % 5 ≠ 0 ∧
    (3 - 2 : Int) * (3 - 2) < 5 ∧
    cyc5Norm 1 0 1 0 0 = 1 ∧
    cyc5OrbitSum 1 0 1 0 0 = 6 ∧
    cyc5OrbitSum 1 0 1 0 0 >= 4 := by
  decide

/-! ## Part II: Exact Binomial and q-ary Krawtchouk Polynomials -/

/-- Exact fast binomial coefficient C(n, k) = n(n-1)...(n-k+1) / k!. -/
def choose (n k : Nat) : Nat :=
  if k > n then 0
  else
    let rec go (rem acc : Nat) : Nat :=
      match rem with
      | 0 => acc
      | rem' + 1 =>
        let step := k - rem'
        go rem' (acc * (n - step + 1) / step)
    go k 1

/-- Exact q-ary Krawtchouk polynomial K_k^(q)(i) = sum_{j=0}^k (-1)^j (q-1)^(k-j) C(i,j) C(n-i,k-j). -/
def krawtchoukQ (q n k i : Nat) : Int :=
  let rec go (j : Nat) (acc : Int) : Int :=
    match j with
    | 0 => acc + (((q - 1) ^ k : Nat) : Int) * (choose (n - i) k : Int)
    | j' + 1 =>
      let jCur := j' + 1
      let term : Int :=
        if jCur <= i && k >= jCur && k - jCur <= n - i then
          let mag : Int := ((((q - 1) ^ (k - jCur)) * choose i jCur * choose (n - i) (k - jCur) : Nat) : Int)
          if jCur % 2 == 1 then -mag else mag
        else 0
      go j' (acc + term)
  go k 0

def krawtchouk3 (n k i : Nat) : Int := krawtchoukQ 3 n k i
def krawtchouk4 (n k i : Nat) : Int := krawtchoukQ 4 n k i
def krawtchouk5 (n k i : Nat) : Int := krawtchoukQ 5 n k i

private theorem mul_nonpos_of_nonneg_of_nonpos {a b : Int} (ha : 0 <= a) (hb : b <= 0) : a * b <= 0 := by
  have h := Int.mul_le_mul_of_nonneg_left hb ha
  simpa using h

""")

    # Emit all shared Krawtchouk decide theorems
    lines.append("/-! ### Kernel-Verified Krawtchouk Coefficients -/\n")
    for (q, n, k, i) in sorted(needed_kraw):
        val = krawtchouk_q(q, n, k, i)
        fn = {3: "krawtchouk3", 4: "krawtchouk4", 5: "krawtchouk5"}[q]
        lines.append(f"private theorem k{q}_{n}_{k}_{i} : {fn} {n} {k} {i} = {val} := by decide")
    lines.append("")

    theorem_names = [
        "eisenstein_norm_eq",
        "eisenstein_norm_nonneg",
        "eisenstein_norm_mod3_and_ge_one",
        "eisenstein_mod3_zero_not_div9",
        "parity_norm_odd_ge_one",
        "cyc5_norm_mod5_eq",
        "cyc5_galois_amgm_eq",
        "cyc5_orbit_sum_eq_sos",
        "cyc5_orbit_sum_ge_rho5",
        "cyc5_galois_orbit_ge_four",
        "cyc5_pointwise_lt_one_orbit_ge_four",
    ]

    for section_q, section_title in [
        (3, "Part III: All 8 Ternary Code Record-Breaking Farkas Refutations"),
        (4, "Part IV: All 13 Quaternary Code Record-Breaking Farkas Refutations"),
        (5, "Part V: All 10 Quinary Code Record-Breaking Farkas Refutations"),
    ]:
        lines.append(f"/-! ## {section_title} -/\n")
        for (q, key, entry, cleared, U_ints, V_eq, slacks, gap) in prepared:
            if q != section_q:
                continue
            cert = entry["cert"]
            n, d, M = cert["n"], cert["d"], cert["M"]
            vi = cert["var_indices"]
            new_ub = entry["new_ub"]
            brw = entry["brouwer_ub"]
            fn_k = {3: "krawtchouk3", 4: "krawtchouk4", 5: "krawtchouk5"}[q]
            tag = f"q{q}_n{n}_d{d}_M{M}"
            prefix_q = {3: "ternary", 4: "quaternary", 5: "quinary"}[q]
            thm_name = f"{prefix_q}_A{q}_{n}_{d}_M{M}_infeasible"
            theorem_names.append(thm_name)

            # Define Yk helper for this theorem
            x_args = " ".join(f"X{i}" for i in vi)
            yk_name = f"Yk_{tag}"
            yk_terms = [f"{fn_k} {n} k 0 * S"] + [f"{fn_k} {n} k {i} * X{i}" for i in vi]
            lines.append(f"def {yk_name} (k : Nat) (S {x_args} : Int) : Int :=")
            lines.append(f"  {M} * (" + " + ".join(yk_terms) + ")")

            # Emit kernel decide checks for rho, capacity RHS, and Eisenstein/parity floor
            check_idx = 0
            for c in cleared:
                check_idx += 1
                if c["kind"] == "capacity":
                    lines.append(
                        f"theorem cap_check_{tag}_{check_idx} : "
                        f"{q}^{c['s']} * ({c['Q_cap']} * {c['U_s']} * {c['U_s']} + {c['R_cap']} * {c['R_cap']}) - {M} * {M} = {c['ub']} := by decide"
                    )
                elif c["kind"] in ("integrality", "primal_integrality"):
                    lines.append(
                        f"theorem rho_check_{tag}_{check_idx} : "
                        f"({M} % {c['ord_sub']}) * ({c['ord_sub']} - ({M} % {c['ord_sub']})) = {c['rho']} := by decide"
                    )
                elif c["kind"] == "delsarte" and c["lb"] > 0:
                    lines.append(
                        f"theorem floor_check_{tag}_{check_idx} : "
                        f"{(q - 1) ** c['k']} * choose {n} {c['k']} = {c['lb']} := by decide"
                    )

            # Theorem signature
            lines.append(f"/-- Record refutation: A_{q}({n}, {d}) <= {new_ub} (Brouwer {brw} -> {new_ub}, excluding M = {M}, {len(cleared)} active cuts). -/")
            lines.append(f"theorem {thm_name}")
            lines.append(f"    (S {x_args} : Int)")
            lines.append(f"    (hS : S > 0)")
            x_hyps = " ".join(
                f"({'_hX' if slacks[idx] == 0 else 'hX'}{i} : X{i} >= 0)"
                for idx, i in enumerate(vi)
            )
            lines.append(f"    {x_hyps}")
            sum_x = " + ".join(f"X{i}" for i in vi)
            lines.append(f"    (hsum : {sum_x} = {M - 1} * S)")

            cut_hyps = []
            used_kraw_lemmas = set()
            for j, c in enumerate(cleared):
                hname = f"hC{j + 1}"
                cut_hyps.append(hname)
                for k in c["used_ks"]:
                    for i in [0] + vi:
                        used_kraw_lemmas.add(f"k{q}_{n}_{k}_{i}")
                if c["kind"] == "delsarte":
                    if c["lb"] == 0:
                        lines.append(f"    ({hname} : {yk_name} {c['k']} S {x_args} >= 0)")
                    else:
                        lines.append(f"    ({hname} : {yk_name} {c['k']} S {x_args} >= {c['lb']} * S)")
                elif c["kind"] == "capacity":
                    lhs = format_linear_sum([(c["c_int"][k], f"{yk_name} {k} S {x_args}") for k in sorted(c["c_int"])])
                    lines.append(f"    ({hname} : {lhs} <= {c['L'] * c['ub']} * S)")
                elif c["kind"] == "integrality":
                    lhs = format_linear_sum([(c["c_int"][k], f"{yk_name} {k} S {x_args}") for k in sorted(c["c_int"])])
                    lines.append(f"    ({hname} : {lhs} >= {c['L'] * c['rho']} * S)")
                elif c["kind"] == "primal_integrality":
                    inner_terms = [(c["L"], "S")] + [(c["w_int"][i], f"X{i}") for i in vi if i in c["w_int"]]
                    inner = format_linear_sum(inner_terms)
                    lines.append(f"    ({hname} : {c['ord_sub']} * {M} * ({inner}) >= {c['L']} * ({M} * {M} + {c['rho']}) * S)")

            lines.append("    : False := by")
            if used_kraw_lemmas:
                yk_hyps = " ".join(f"hC{j + 1}" for j, c in enumerate(cleared) if c["used_ks"])
                simp_list = ", ".join([yk_name] + sorted(used_kraw_lemmas))
                lines.append(f"  simp only [{simp_list}] at {yk_hyps}")

            m_names = []
            for j, (c, U) in enumerate(zip(cleared, U_ints)):
                hname = f"hC{j + 1}"
                mname = f"hm{j + 1}"
                m_names.append(mname)
                if c["kind"] == "delsarte" and c["lb"] == 0:
                    lines.append(f"  have {mname} := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= {U}) (Int.neg_nonpos_of_nonneg {hname})")
                elif c["kind"] == "capacity":
                    lines.append(f"  have {mname} := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= {U}) (Int.sub_nonpos_of_le {hname})")
                else:
                    # A >= B  <=>  B <= A  <=>  B - A <= 0
                    lines.append(f"  have {mname} := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) <= {U}) (Int.sub_nonpos_of_le {hname})")

            lines.append(f"  have heq : {V_eq} * ({sum_x} - {M - 1} * S) <= 0 := by")
            lines.append(f"    rw [hsum, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0")
            lines.append(f"  clear {' '.join(cut_hyps)} hsum")

            # Fold Int.add_nonpos
            comb = m_names[0]
            for mn in m_names[1:] + ["heq"]:
                comb = f"Int.add_nonpos ({comb}) {mn}"
            lines.append(f"  have hcomb := {comb}")
            lines.append(f"  clear {' '.join(m_names)} heq")
            lines.append("  omega\n")

    lines.append("/-! ## Part VI: Axiom Audit (`#print axioms`) -/\n")
    for tn in theorem_names:
        lines.append(f"#print axioms {tn}")
    lines.append("\nend QaryFarkasMaster\n")

    out_path = base / "lean/qary_farkas_master.lean"
    out_path.write_text("\n".join(lines))
    print(f"Generated {out_path} ({len(lines)} lines, {len(prepared)} record refutation theorems + 11 algebraic lemmas)")


if __name__ == "__main__":
    generate_master_lean()
