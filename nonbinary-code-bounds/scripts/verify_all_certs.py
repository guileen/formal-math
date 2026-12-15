#!/usr/bin/env python3
"""
Standalone Zero-Dependency Exact Rational Blind Verifier (Python 3 stdlib only: fractions.Fraction).

Independently re-verifies every Farkas refutation certificate across:
  - Ternary codes   A_3(n, d)  (certificates/ternary_full_sweep_certs.json)
  - Quaternary codes A_4(n, d) (certificates/quaternary_farkas_certs.json)
  - Quinary codes   A_5(n, d)  (certificates/quinary_farkas_certs.json)

Zero floating-point arithmetic is used in any verification check.
"""
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

# Documented external Brouwer-table baselines referenced by shortening-capacity cuts
# or auxiliary trivial-capacity sweep certificates (checked explicitly as DAG roots).
BROUWER_BASELINES: dict[tuple[int, int, int], tuple[int, str]] = {
    (3, 7, 3): (111, "Brouwer ternary-1.html"),
    (3, 7, 4): (33, "Brouwer ternary-1.html (exact A_3(7,4)=33)"),
    (3, 8, 4): (99, "Brouwer ternary-1.html"),
    (3, 13, 4): (19270, "Brouwer ternary-1.html"),
    (3, 11, 7): (36, "Brouwer ternary-1.html"),
    (3, 12, 7): (108, "Brouwer ternary-1.html"),
    (3, 15, 7): (2204, "Brouwer ternary-1.html"),
    (4, 7, 5): (32, "Brouwer quaternary-1.html"),
    (4, 8, 5): (128, "Brouwer quaternary-1.html"),
    (4, 9, 5): (512, "Brouwer quaternary-1.html"),
    (5, 7, 5): (87, "Brouwer 5ary-1.html"),
    (5, 8, 5): (435, "Brouwer 5ary-1.html"),
}


def resolve_u_s_provenance(
    q: int, n: int, d: int, s: int, u_s: int, verified_ubs: dict[tuple[int, int, int], int]
) -> tuple[bool, str, str]:
    sub_key = (q, n - s, d)
    if sub_key in verified_ubs and verified_ubs[sub_key] <= u_s:
        return True, "INTERNAL_CERT", f"A_{q}({n - s},{d})<={verified_ubs[sub_key]} (verified earlier in DAG)"
    if sub_key in BROUWER_BASELINES and BROUWER_BASELINES[sub_key][0] <= u_s:
        ub, src = BROUWER_BASELINES[sub_key]
        return True, "BROUWER_TABLE", f"A_{q}({n - s},{d})<={ub} ({src})"
    return False, "UNVERIFIED", f"unverified U_s={u_s} for A_{q}({n - s},{d})"


def krawtchouk_q(q: int, n: int, k: int, i: int) -> int:
    total = 0
    for j in range(min(k, i) + 1):
        if k - j <= n - i:
            sign = -1 if (j % 2 == 1) else 1
            total += sign * ((q - 1) ** (k - j)) * math.comb(i, j) * math.comb(n - i, k - j)
    return total


def rho_N(N: int, M: int) -> int:
    r = M % N
    return r * (N - r)


def capacity_rhs(q: int, s: int, M: int, U_s: int) -> int:
    if M > (q ** s) * U_s:
        return -1
    Q, R = divmod(M, U_s)
    return (q ** s) * (Q * U_s * U_s + R * R) - M * M


def span_and_omega_fp(p: int, basis: list[list[int]]) -> tuple[int, dict[int, int]]:
    if not basis:
        return 1, {}
    n = len(basis[0])
    span = [tuple([0] * n)]
    for b in basis:
        new_elems = []
        for u in span:
            for c in range(1, p):
                new_elems.append(tuple((u[j] + c * b[j]) % p for j in range(n)))
        span.extend(new_elems)
    uniq = set(span)
    omega = {}
    for u in uniq:
        w = sum(1 for x in u if x != 0)
        if w > 0:
            omega[w] = omega.get(w, 0) + 1
    return len(uniq), omega


def hamming_weight_f4_packed(x: int) -> int:
    w = 0
    while x:
        if x & 3:
            w += 1
        x >>= 2
    return w


def span_and_omega_f4_packed(basis: list[int]) -> tuple[int, dict[int, int]]:
    span = [0]
    for b in basis:
        span.extend([u ^ b for u in span])
    uniq = set(span)
    omega = {}
    for u in uniq:
        w = hamming_weight_f4_packed(u)
        if w > 0:
            omega[w] = omega.get(w, 0) + 1
    return len(uniq), omega


def verify_cert(
    q: int, cert: dict, verified_ubs: dict[tuple[int, int, int], int] | None = None
) -> tuple[bool, str, list[str]]:
    if verified_ubs is None:
        verified_ubs = {}
    cap_sources: list[str] = []

    if cert.get("trivial_capacity"):
        n, d, s, U_s, M = cert["n"], cert["d"], cert["s"], cert["U_s"], cert["M"]
        ok_u, tag, detail = resolve_u_s_provenance(q, n, d, s, U_s, verified_ubs)
        if not ok_u:
            return False, f"trivial capacity provenance failed: {detail}", cap_sources
        cap_sources.append(tag)
        if M > (q ** s) * U_s:
            return True, f"TRIVIAL CAPACITY M={M} > {q}^{s}*{U_s} [{tag}: {detail}]", cap_sources
        return False, "invalid trivial capacity", cap_sources

    n, d, M = cert["n"], cert["d"], cert["M"]
    var_indices = list(range(d, n + 1))
    if var_indices != cert["var_indices"]:
        return False, "var_indices mismatch", cap_sources

    K = {k: {i: krawtchouk_q(q, n, k, i) for i in [0] + var_indices} for k in range(n + 1)}
    denom_k = {k: ((q - 1) ** k) * math.comb(n, k) for k in range(n + 1)}
    v_eq = Fraction(cert["v_eq"][0], cert["v_eq"][1])
    col_sums = [Fraction(0) for _ in var_indices]
    rhs_sum = Fraction(0)

    p_char = 2 if q == 4 else q  # characteristic prime for norm obstruction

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
            expected_lb = Fraction(denom_k[k]) if (M % p_char != 0) else Fraction(0)
            if coeffs_k != {k: Fraction(1)} or bound > expected_lb:
                return False, f"invalid delsarte/norm-floor cut {term['name']}", cap_sources
            for idx, i in enumerate(var_indices):
                col_sums[idx] += u * (-M * K[k][i])
            rhs_sum += u * (M * K[k][0] - bound)

        elif fam == "capacity":
            s, U_s = meta["s"], meta["U_s"]
            ok_u, tag, detail = resolve_u_s_provenance(q, n, d, s, U_s, verified_ubs)
            if not ok_u:
                return False, f"capacity provenance failed in {term['name']}: {detail}", cap_sources
            cap_sources.append(tag)
            coeffs_k = {int(kk): Fraction(v[0], v[1]) for kk, v in term["coeffs_k"].items()}
            expected_ub = Fraction(capacity_rhs(q, s, M, U_s))
            expected_coeffs = {k: Fraction(math.comb(s, k), math.comb(n, k)) for k in range(1, s + 1)}
            if coeffs_k != expected_coeffs or bound < expected_ub:
                return False, f"invalid capacity cut {term['name']}", cap_sources
            const_term = sum(ck * M * K[k][0] for k, ck in coeffs_k.items())
            for idx, i in enumerate(var_indices):
                col_sums[idx] += u * sum(ck * M * K[k][i] for k, ck in coeffs_k.items())
            rhs_sum += u * (bound - const_term)

        elif fam == "integrality":
            if q == 4:
                m = meta["m_f2"]
                basis = meta["basis_packed"]
                if len(basis) != m or any(v < 0 or v >= (1 << (2 * n)) for v in basis):
                    return False, f"invalid packed basis in {term['name']}", cap_sources
                sz, omega = span_and_omega_f4_packed(basis)
                ord_sub = 1 << m
            else:
                t = meta["t"]
                basis = meta["basis"]
                if len(basis) != t or any(len(v) != n or any(x not in range(q) for x in v) for v in basis):
                    return False, f"invalid F_{q} basis in {term['name']}", cap_sources
                sz, omega = span_and_omega_fp(q, basis)
                ord_sub = q ** t
            if sz != ord_sub:
                return False, f"subspace not linearly independent in {term['name']}", cap_sources
            coeffs_k = {int(kk): Fraction(v[0], v[1]) for kk, v in term["coeffs_k"].items()}
            expected_coeffs = {k: Fraction(cnt, denom_k[k]) for k, cnt in omega.items()}
            expected_lb = Fraction(rho_N(ord_sub, M))
            if coeffs_k != expected_coeffs or bound > expected_lb:
                return False, f"invalid integrality cut {term['name']}", cap_sources
            const_term = sum(ck * M * K[k][0] for k, ck in coeffs_k.items())
            for idx, i in enumerate(var_indices):
                col_sums[idx] += u * (-sum(ck * M * K[k][i] for k, ck in coeffs_k.items()))
            rhs_sum += u * (const_term - bound)

        elif fam == "primal_integrality":
            if q == 4:
                m_dual, r_f2 = meta["m_dual"], meta["r_f2"]
                if m_dual + r_f2 != 2 * n:
                    return False, f"m_dual + r_f2 != 2n in {term['name']}", cap_sources
                basis_V = meta["basis_V_packed"]
                if len(basis_V) != r_f2 or any(v < 0 or v >= (1 << (2 * n)) for v in basis_V):
                    return False, f"invalid basis_V_packed in {term['name']}", cap_sources
                if r_f2 <= 14:
                    sz, omega_V = span_and_omega_f4_packed(basis_V)
                    if sz != (1 << r_f2):
                        return False, f"basis_V not independent in {term['name']}", cap_sources
                else:
                    full, rem = r_f2 // 2, r_f2 % 2
                    expected_basis = []
                    for j in range(full):
                        expected_basis.append(1 << (2 * j))
                        expected_basis.append(2 << (2 * j))
                    if rem:
                        expected_basis.append(1 << (2 * full))
                    if basis_V != expected_basis:
                        return False, f"large basis_V not standard coordinate basis in {term['name']}", cap_sources
                    omega_V = {}
                    for j in range(1, full + rem + 1):
                        cnt = (3 ** j) * math.comb(full, j) + ((3 ** (j - 1)) * math.comb(full, j - 1) if rem else 0)
                        if cnt > 0:
                            omega_V[j] = cnt
                ord_sub = 1 << m_dual
            else:
                t, r = meta["t"], meta["r"]
                if t + r != n:
                    return False, f"t+r != n in {term['name']}", cap_sources
                basis_V = meta["basis_V"]
                if len(basis_V) != r or any(len(v) != n or any(x not in range(q) for x in v) for v in basis_V):
                    return False, f"invalid basis_V in {term['name']}", cap_sources
                sz, omega_V = span_and_omega_fp(q, basis_V)
                if sz != q ** r:
                    return False, f"basis_V not independent in {term['name']}", cap_sources
                ord_sub = q ** t
            expected_lb = Fraction(rho_N(ord_sub, M))
            if bound > expected_lb:
                return False, f"invalid primal_integrality bound in {term['name']}", cap_sources
            scale = ord_sub * M
            for idx, j in enumerate(var_indices):
                col_sums[idx] += u * (-Fraction(scale * omega_V.get(j, 0), denom_k[j]))
            rhs_sum += u * Fraction(scale - (M * M + bound))
        else:
            return False, f"unknown family {fam}", cap_sources

    for idx, i in enumerate(var_indices):
        if col_sums[idx] + v_eq < 0:
            return False, f"dual feasibility failed at i={i}", cap_sources

    farkas_val = rhs_sum + v_eq * (M - 1)
    if farkas_val >= 0:
        return False, f"farkas_val >= 0: {farkas_val}", cap_sources
    return True, f"PASS (cuts={len(cert['active_cuts'])}, farkas={float(farkas_val):.3e})", cap_sources


def main():
    root = Path(__file__).resolve().parent.parent
    cert_dir = root / "certificates"
    files = [
        (3, cert_dir / "ternary_full_sweep_certs.json"),
        (4, cert_dir / "quaternary_farkas_certs.json"),
        (5, cert_dir / "quinary_farkas_certs.json"),
    ]
    total_certs = 0
    total_records = 0
    total_aux = 0
    rec_self = 0
    rec_internal_cap = 0
    rec_brouwer_cap = 0
    verified_ubs: dict[tuple[int, int, int], int] = {}

    for q, path in files:
        if not path.exists():
            print(f"[SKIP] {path.name} not found")
            continue
        data = json.loads(path.read_text())
        certs = data["certificates"]
        rec_keys = {r["cert_key"] for r in data.get("record_breaks", [])}
        ok_cnt = 0
        # Sort by (n, d, M) so shorter-length bounds are verified before dependent longer-length bounds.
        ordered = sorted(certs.items(), key=lambda kv: (kv[1]["n"], kv[1]["d"], kv[1]["M"], kv[0]))
        for key, entry in ordered:
            ok, msg, cap_sources = verify_cert(q, entry["cert"], verified_ubs)
            if not ok:
                print(f"[FAIL] q={q} {key}: {msg}")
                sys.exit(1)
            n, d, M = entry["n"], entry["d"], entry["M"]
            verified_ubs[(q, n, d)] = min(verified_ubs.get((q, n, d), M - 1), M - 1)
            ok_cnt += 1
            if key in rec_keys:
                if not cap_sources:
                    rec_self += 1
                elif "BROUWER_TABLE" in cap_sources:
                    rec_brouwer_cap += 1
                else:
                    rec_internal_cap += 1
            else:
                total_aux += 1
        total_certs += ok_cnt
        total_records += len(rec_keys)
        aux_cnt = len(certs) - len(rec_keys)
        print(
            f"[PASS] q={q} ({path.name}): {ok_cnt}/{len(certs)} exact certificates verified "
            f"({len(rec_keys)} Brouwer record breaks + {aux_cnt} auxiliary LP-floor sweep certs)"
        )
    print(
        f"\nALL VERIFIED: {total_certs} exact rational Farkas/capacity certificates "
        f"({total_records} Brouwer record breaks: {rec_self} zero-capacity self-contained, "
        f"{rec_internal_cap} cascading from internal verified records, "
        f"{rec_brouwer_cap} using external Brouwer baseline; "
        f"+ {total_aux} auxiliary non-record sweep certificates) — 0 failures."
    )


if __name__ == "__main__":
    main()
