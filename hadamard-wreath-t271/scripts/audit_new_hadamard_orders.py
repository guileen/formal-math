#!/usr/bin/env python3
"""
audit_new_hadamard_orders.py
22-construction incremental-reach audit against Egan, Kotsireas, London, and O Cathain
(arXiv:2610.27175v3, 13 Dec 2026, Tables 3, 4, and 7) for semiprime Hadamard orders
N = 4 * t * s === 4 (mod 8) realized unconditionally by T(t) via:
  - F_t (r=0): N = 2 * t * (q + 1) = 4 * t * s, where q = 2s - 1 === 1 (mod 4) is a prime power
               (Cooper-Wallis 1972 + Turyn 1972 Williamson-type W(s)).
  - G_t      : N = t * (q + 1) = 4 * t * s, where q = 4s - 1 === 3 (mod 8) is a prime power
               (Seberry-Yamada / Paley-Miyamoto plug-in with T(t)).

Important attribution and scope caveats:
  1. Periodic T-matrices of order t = 271 (with row sums (a,b,b,b), t = a^2 + 3b^2) were
     independently constructed by A. Kolpakov (butson_towers, Nov 2026; [R19] in
     arXiv:2610.27175v3 Table 7). Removing t from `known_t_prior` measures the incremental
     multiplicative reach of the T(t) ingredient over the remaining Table 4/Table 7 landscape,
     NOT chronological priority over Kolpakov and NOT a formal completeness proof.
  2. All 22 rows of Egan et al. (arXiv:2610.27175v3, Table 4) are screened syntactically:
       Direct (6): Paley I, Paley II, Sylvester, Spence, Mathon, Seberry-Whiteman
       Recursive (15): Turyn (BH(n,4)), Cooper-Wallis, Paley-Miyamoto blocks, Williamson,
                       Miyamoto II, Agaian, Kronecker, CHK, CSZ, Kamali-Kharaghani,
                       Miyamoto III, Miyamoto I (incl. Yamada 1989), Seberry-Yamada (8q),
                       Kiyasu-Yamada, Kline
       Sporadic (1): Computer search / small orders <= 10,000
     Syntactic checks cannot formally exclude unknown sporadic WT(m), unknown BH(2m,4), or
     future computer constructions; conversely, Kiyasu-Yamada / Kline form matches
     (q = m - 2 === 1 mod 4 prime power) are flagged conservatively even when existence of the
     auxiliary QC((q+3)/2) or W(q+3, q+1) matrix is unverified (e.g., s = 229, N = 248,236).
"""

import json
import math
import sys
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def prime_power_base(n: int):
    """Return (p, e) if n = p^e is a prime power (e >= 1), else None."""
    if n < 2:
        return None
    if is_prime(n):
        return (n, 1)
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            tmp = n
            while tmp % d == 0:
                tmp //= d
                e += 1
            return (d, e) if tmp == 1 else None
        d += 1 if d == 2 else 2
    return None


def is_prime_power(n: int) -> bool:
    return prime_power_base(n) is not None


def known_prime_t_orders_below(limit: int = 1000) -> set[int]:
    """
    Conservative superset of odd primes s < limit for which periodic T-matrices T(s)
    are reported in arXiv:2610.27175v3 (Tables 3 & 7) and pre-Dec-2026 literature:
      - All odd primes < 149 (Table 3 lists 149 as the smallest open T-matrix order;
        includes 97, 109 Kumar; 103 Schneider [R29]; 127 Kolpakov [R19];
        139 RequirePants [R27])
      - Golay-derived T(2g+1) & T(g+1) for g = 2^a * 10^b * 26^c
      - Explicit Table 7 / contemporaneous primes:
        151 (Schumer [R30]), 163 & 181 (Jones [R9]), 197 (Kumar [69]),
        211, 307, 313, 331, 421 (RequirePants [R27]), 463 (Wind [R32]),
        271, 547, 631 (Kolpakov [R19]).
    """
    known: set[int] = set()
    for p in range(3, 149):
        if is_prime(p):
            known.add(p)
    golay = set()
    a = 1
    while a <= limit:
        b = 1
        while a * b <= limit:
            c = 1
            while a * b * c <= limit:
                golay.add(a * b * c)
                c *= 26
            b *= 10
        a *= 2
    for g in golay:
        if 2 * g + 1 < limit and is_prime(2 * g + 1):
            known.add(2 * g + 1)
        if g + 1 >= 3 and g + 1 < limit and is_prime(g + 1):
            known.add(g + 1)
    for p in [151, 163, 181, 197, 211, 271, 307, 313, 331, 421, 463, 547, 631]:
        if p < limit and is_prime(p):
            known.add(p)
    return known


def is_known_wt(w: int) -> bool:
    """Check if Williamson-type matrices WT(w) are known in Table 3 / Table 7."""
    if w <= 69 and w % 2 == 1:
        return True
    if w in {77, 111, 127, 151, 247}:
        return True
    # Turyn 1972: (q+1)/2 for prime power q === 1 (mod 4) <=> 2w - 1 prime power === 1 (mod 4)
    q = 2 * w - 1
    return is_prime_power(q) and (q % 4 == 1)


def is_spence_odd_part(m: int) -> bool:
    """Check if m = 1 + q + q^2 (q prime power) or m = 3^k.
    NOTE: narrower than the Table 4 'Spence' row text. Relaxing to any integer q >= 2
    adds hits only at s in {3, 331} (both already in the prior T-prime set), so the
    28-order incremental-reach list and 16 exclusions are unchanged (checked 2026-12-15)."""
    pp = prime_power_base(m)
    if pp and pp[0] == 3:
        return True
    disc = 4 * m - 3
    r = math.isqrt(disc)
    if r * r == disc and (r - 1) % 2 == 0:
        q = (r - 1) // 2
        if q >= 2 and is_prime_power(q):
            return True
    return False


def is_mathon_half_minus_1(val: int) -> bool:
    """Check if val = q^2 * (q + 2) with q, q+2 prime powers and q === 3 (mod 4)."""
    qmax = int(round(val ** (1.0 / 3.0))) + 3
    for q in range(3, qmax + 1, 4):
        prod = q * q * (q + 2)
        if prod == val:
            if is_prime_power(q) and is_prime_power(q + 2):
                return True
        elif prod > val:
            break
    return False


def is_seberry_whiteman_half_minus_1(val: int) -> bool:
    """Check if val = 5 * 9^(2k+1)."""
    if val % 5 != 0:
        return False
    x = val // 5
    e = 0
    while x % 9 == 0:
        x //= 9
        e += 1
    return x == 1 and (e % 2 == 1)


def is_whiteman_williamson(m: int) -> bool:
    """Check if m = q(q+1)/2 for a prime power q === 1 (mod 4)."""
    disc = 1 + 8 * m
    r = math.isqrt(disc)
    if r * r == disc and (r - 1) % 2 == 0:
        q = (r - 1) // 2
        if q % 4 == 1 and is_prime_power(q):
            return True
    return False


def is_xia_liu_williamson(m: int) -> bool:
    """Check if m = q^2 for a prime power q === 1 (mod 4)."""
    r = math.isqrt(m)
    return r * r == m and (r % 4 == 1) and is_prime_power(r)


def audit_22_constructions(t: int, s: int, known_t_prior: set[int]) -> dict:
    """
    Screen all 22 construction rows from Egan et al. (arXiv:2610.27175v3, Table 4)
    on N = 4 * t * s === 4 (mod 8) (t, s odd primes), evaluating coverage WITHOUT T(t).
    """
    m = t * s
    N = 4 * m
    assert N % 8 == 4

    res = {}
    q2 = N // 2 - 1
    ppm = prime_power_base(m)
    h_miy1 = (ppm is not None) and (m % 4 == 1)

    # ---- Direct constructions (6) ----
    # 1. Paley I: q + 1, q === 3 (mod 4) prime power
    pp1 = prime_power_base(N - 1)
    h1 = (pp1 is not None) and ((N - 1) % 4 == 3)
    res["Paley_I"] = {"hit": h1, "reason": f"N-1={N-1} is pp {pp1}" if h1 else f"N-1={N-1} not prime power"}

    # 2. Paley II: 2(q + 1), q = N/2 - 1 === 1 (mod 4) prime power
    pp2 = prime_power_base(q2)
    h2 = (pp2 is not None) and (q2 % 4 == 1)
    res["Paley_II"] = {"hit": h2, "reason": f"N/2-1={q2} is pp {pp2}" if h2 else f"N/2-1={q2} not prime power"}

    # 3. Sylvester: 2^a
    res["Sylvester"] = {"hit": False, "reason": "N === 4 (mod 8), odd part > 1"}

    # 4. Spence: 4(1 + q + q^2), q restricted to prime powers here (see docstring), also 4 * 3^k
    h4 = is_spence_odd_part(m)
    res["Spence"] = {"hit": h4, "reason": f"m={m} matches Spence form" if h4 else f"m={m} != 1+q+q^2 and != 3^k"}

    # 5. Mathon: 2(q^2(q+2) + 1)
    h5 = is_mathon_half_minus_1(q2)
    res["Mathon"] = {"hit": h5, "reason": f"N/2-1={q2} matches Mathon" if h5 else f"N/2-1={q2} != q^2(q+2)"}

    # 6. Seberry-Whiteman: 2(5*9^(2t+1) + 1)
    h6 = is_seberry_whiteman_half_minus_1(q2)
    res["Seberry_Whiteman"] = {"hit": h6, "reason": "matches 5*9^(2k+1)" if h6 else f"N/2-1={q2} != 5*9^(2k+1)"}

    # ---- Recursive constructions (15) ----
    # 7. Turyn (BH(n, 4)): 2n given BH(n, 4) with n = 2*t*s
    res["Turyn_BH4"] = {
        "hit": False,
        "reason": f"requires BH({2*m},4); no analytic family hit checked (open BH(2m,4) not formally excluded)",
    }

    # 8. Cooper-Wallis (prior to T(t)): 4*t'*w with prior T(t') and known WT(w)
    h8 = (s in known_t_prior) and is_known_wt(t)
    res["Cooper_Wallis_prior"] = {
        "hit": h8,
        "reason": f"T({s}) in prior set and WT({t}) known" if h8 else f"T({s}) not in prior T-prime set; T({t}) excluded in differential audit",
    }

    # 9. Paley and Miyamoto blocks (prior to T(t)): 4*s'*t' with prior T(t') and 4*s'-1 === 3 (mod 8) pp
    # (For t'=1, reduces to Paley I above; for t'=s in known_t_prior, requires 4*t-1 === 3 (mod 8) pp)
    h9 = h1 or ((s in known_t_prior) and is_prime_power(4 * t - 1) and ((4 * t - 1) % 8 == 3))
    res["Paley_Miyamoto_blocks_prior"] = {
        "hit": h9,
        "reason": "covered by Paley I or prior T(s)" if h9 else f"4*{t}-1={4*t-1} (pp={is_prime_power(4*t-1)}), T({s}) not in prior set",
    }

    # 10. Williamson array: 4w given direct WT(w) (Turyn, Whiteman, Xia-Liu)
    h10 = h2 or is_whiteman_williamson(m) or is_xia_liu_williamson(m)
    res["Williamson_array"] = {
        "hit": h10,
        "reason": f"analytic WT({m}) family hit" if h10 else f"no Turyn/Whiteman/Xia-Liu WT({m}) (sporadic WT({m}) unverified)",
    }

    # 11. Miyamoto II: WT(q) for q === 1 (mod 4) prime power (given symmetric BH((q-1)/2, 4)), reaching 4*t'*q
    # Semiprime N = 4*t*s without T(t): t'=1, q=t*s === 1 (mod 4) pp (s=t), OR t'=s in known_t_prior, q=t === 1 (mod 4) pp.
    h11 = h_miy1 or ((s in known_t_prior) and is_prime_power(t) and (t % 4 == 1))
    res["Miyamoto_II"] = {
        "hit": h11,
        "reason": f"q={m} === 1 (mod 4) pp (s={s})" if h11 else f"m={m} not pp === 1 (mod 4) and t={t} === {t % 4} (mod 4)",
    }

    # 12. Agaian: 8ab -> 8 | N
    res["Agaian"] = {"hit": False, "reason": "Agaian yields 8 | N, while N === 4 (mod 8)"}

    # 13. Kronecker: ab with 4|a, 4|b -> 16 | N
    res["Kronecker"] = {"hit": False, "reason": "Kronecker yields 16 | N, while N === 4 (mod 8)"}

    # 14. CHK: 8(x+y) -> 8 | N
    res["CHK"] = {"hit": False, "reason": "CHK yields 8 | N, while N === 4 (mod 8)"}

    # 15. CSZ: 16abcd -> 16 | N
    res["CSZ"] = {"hit": False, "reason": "CSZ yields 16 | N, while N === 4 (mod 8)"}

    # 16. Kamali-Kharaghani: 8(g*g1 + g2) -> 8 | N
    res["Kamali_Kharaghani"] = {"hit": False, "reason": "Kamali-Kharaghani yields 8 | N, while N === 4 (mod 8)"}

    # 17. Miyamoto III: 8q -> 8 | N
    res["Miyamoto_III"] = {"hit": False, "reason": "Miyamoto III yields 8 | N, while N === 4 (mod 8)"}

    # 18. Miyamoto I (and Yamada 1989 for q === 1 mod 8): 4q, q = m === 1 (mod 4) pp given H(q-1)
    res["Miyamoto_I"] = {
        "hit": h_miy1,
        "reason": f"q=m={m}={ppm[0]}^{ppm[1]} === 1 (mod 4) pp (H(q-1) exists; covers Yamada 1989 when mod 8 == 1)" if h_miy1 else f"m={m} not prime power === 1 (mod 4)",
    }

    # 19. Seberry-Yamada (8q): 8q -> 8 | N
    res["Seberry_Yamada_8q"] = {"hit": False, "reason": "Seberry-Yamada 8q yields 8 | N, while N === 4 (mod 8)"}

    # 20. Kiyasu-Yamada: 4(q+2), q === 1 (mod 4) pp, given quaternary conference matrix of order (q+3)/2
    q_ky = m - 2
    pp_ky = prime_power_base(q_ky)
    h20 = (pp_ky is not None) and (q_ky % 4 == 1)
    res["Kiyasu_Yamada"] = {
        "hit": h20,
        "reason": (
            f"conservative syntactic flag: q=m-2={q_ky}={pp_ky[0]}^{pp_ky[1]} === 1 (mod 4) pp "
            f"(QC({(q_ky + 3) // 2}) existence unverified)"
        ) if h20 else f"m-2={q_ky} not prime power === 1 (mod 4)",
    }

    # 21. Kline: 4(q+2), q === 1 (mod 4) prime, given W(q+3, q+1)
    h21 = is_prime(q_ky) and (q_ky % 4 == 1)
    res["Kline"] = {
        "hit": h21,
        "reason": (
            f"conservative syntactic flag: q=m-2={q_ky} prime === 1 (mod 4) "
            f"(W({q_ky + 3},{q_ky + 1}) existence unverified)"
        ) if h21 else f"m-2={q_ky} not prime === 1 (mod 4)",
    }

    # ---- Sporadic / Computer search (1) ----
    # 22. Sporadic / Direct <= 10,000
    h22 = (N <= 10000)
    res["Sporadic_le_10000"] = {"hit": h22, "reason": f"N={N} <= 10000" if h22 else f"N={N} > 10000"}

    return res


def run_audit_for_t(t: int):
    known_t = known_prime_t_orders_below(1000)
    # Exclude t itself to measure incremental multiplicative reach of T(t) vs other prior Table 7 primes.
    known_t_prior = known_t - {t}

    reach_F = []
    reach_G = []
    reach_union = []
    excluded_by_table4 = []
    spot_checks = {}

    for s in range(3, 1000):
        if not is_prime(s):
            continue
        N = 4 * t * s
        qF = 2 * s - 1
        in_F = is_prime_power(qF) and (qF % 4 == 1)
        qG = 4 * s - 1
        in_G = is_prime_power(qG) and (qG % 8 == 3)

        audit = audit_22_constructions(t, s, known_t_prior)
        prior_hits = [k for k, v in audit.items() if v["hit"]]

        if s in (113, 149, 211, 227, 229, 271, 313, 331):
            spot_checks[str(s)] = {
                "s": s,
                "N": N,
                "T_s_in_Table7_prior_set": s in known_t_prior,
                "in_F_t_unconditional": in_F,
                "qF_2s_minus_1": qF,
                "in_G_t_unconditional": in_G,
                "qG_4s_minus_1": qG,
                "table4_22_hits": prior_hits,
                "incremental_reach_hit": (s not in known_t_prior) and (in_F or in_G) and (len(prior_hits) == 0),
                "audit_22": audit,
            }

        if s in known_t_prior:
            continue
        if not (in_F or in_G):
            continue

        entry = {
            "s": s,
            "N": N,
            "family": ("F_t & G_t" if (in_F and in_G) else ("F_t (Cooper-Wallis + Turyn)" if in_F else "G_t (Seberry-Yamada + Paley I)")),
            "q_witness": ({"qF": qF, "qG": qG} if (in_F and in_G) else ({"qF": qF} if in_F else {"qG": qG})),
            "table4_hits": prior_hits,
        }
        if len(prior_hits) == 0:
            reach_union.append(entry)
            if in_F:
                reach_F.append(entry)
            if in_G:
                reach_G.append(entry)
        else:
            excluded_by_table4.append(entry)

    return {
        "t": t,
        "s_bound": 1000,
        "t_self_prior_note": (
            "Periodic T(271) was independently constructed by A. Kolpakov (butson_towers, Nov 2026; [R19] in arXiv:2610.27175v3 Table 7). "
            "Excluding 271 from known_prior_prime_T_orders measures the incremental multiplicative reach of the T(271) ingredient against all other Table 4/Table 7 constructions."
        ),
        "known_prior_prime_T_orders_count": len(known_t_prior),
        "known_prior_prime_T_orders": sorted(known_t_prior),
        "constructions_audited_count": 22,
        "constructions_audited": list(audit_22_constructions(t, 227, known_t_prior).keys()),
        "t271_incremental_reach_count": len(reach_union),
        "t271_incremental_reach_via_F_t_count": len(reach_F),
        "t271_incremental_reach_via_G_t_count": len(reach_G),
        "excluded_by_table4_22_count": len(excluded_by_table4),
        "excluded_by_table4_22": excluded_by_table4,
        "spot_checks": spot_checks,
        "t271_incremental_reach_orders": reach_union,
    }


def main():
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(
        "certificates/new_hadamard_orders_t271.json"
    )
    targets = [int(x) for x in sys.argv[2:]] if len(sys.argv) > 2 else [271]
    report = {
        "reference": "Egan, Kotsireas, London, O Cathain (arXiv:2610.27175v3, 13 Dec 2026, Tables 3, 4, 7) + Kolpakov (butson_towers, Nov 2026) + RequirePants (Nov-Dec 2026)",
        "audit_scope_and_limitations": (
            "Screens all 22 rows of Egan et al. (2610.27175v3) Table 4 syntactically for N = 4*t*s === 4 (mod 8) with s < 1000 prime outside the Table 7 known T-prime snapshot. "
            "Conservative syntactic exclusions include s=229 (q=62057 matches Kiyasu-Yamada/Kline form). "
            "Does not formally exclude unknown sporadic WT(m) or unknown BH(2m,4) (Turyn) constructions."
        ),
        "audits": [run_audit_for_t(t) for t in targets],
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n")

    for a in report["audits"]:
        print(f"=== Audit t={a['t']} (primes s < 1000, not in other Table 7 T-primes, N=4*{a['t']}*s === 4 mod 8) ===")
        print(f"  Incremental reach (0/22 other Table 4 hits, unconditional F_t U G_t): {a['t271_incremental_reach_count']}")
        print(f"    via F_{a['t']} (Cooper-Wallis + Turyn): {a['t271_incremental_reach_via_F_t_count']}")
        print(f"    via G_{a['t']} (Seberry-Yamada + Paley I): {a['t271_incremental_reach_via_G_t_count']}")
        print(f"  Excluded by 22-row Table 4 screen: {a['excluded_by_table4_22_count']}")
        for ex in a["excluded_by_table4_22"][:10]:
            print(f"    EXCLUDED s={ex['s']} N={ex['N']}: {ex['table4_hits']}")
        print("  Smallest 15 incremental-reach orders:")
        for row in a["t271_incremental_reach_orders"][:15]:
            print(f"    H({row['N']}) = 4*{a['t']}*{row['s']}  [{row['family']}, {row['q_witness']}]")


if __name__ == "__main__":
    main()
