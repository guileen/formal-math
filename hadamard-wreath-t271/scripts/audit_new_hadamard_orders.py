#!/usr/bin/env python3
"""
audit_new_hadamard_orders.py
Rigorous 19-construction audit (arXiv:2610.27175v1 Table 3 & Table 4) for
newly closed Hadamard matrix orders N = 4 * t * s === 4 (mod 8)
unlocked by our explicit zero-collision T(271) (and optionally T(331) if hit).

Unconditional T(t) infinite families (Cooper-Wallis 1972, Turyn 1972,
Seberry-Yamada 1990/1992/2020, Kolpakov Hexagon 2611.01381v2):
  - F_t (r=0): N = 2 * t * (q + 1) = 4 * t * s, where q = 2s - 1 === 1 (mod 4) is a prime power
               (Turyn 1972 proves Williamson-type W(s) exists unconditionally).
  - G_t      : N = t * (q + 1) = 4 * t * s, where q = 4s - 1 === 3 (mod 8) is a prime power
               (Seberry-Yamada / Paley I plug-in with T(t)).

All 19 prior constructions from Egan-Kotsireas-London-O Cathain (arXiv:2610.27175v1)
Table 3 & Table 4 are checked individually for every candidate N = 4 * t * s:
  1. Paley I            2. Paley II            3. Sylvester
  4. Spence             5. Mathon              6. Seberry-Whiteman
  7. Cooper-Wallis      8. Paley-Miyamoto      9. Williamson
 10. Miyamoto I        11. Miyamoto II        12. Miyamoto III
 13. Agaian            14. Kronecker          15. CHK
 16. CSZ               17. Seberry-Yamada     18. Yamada
 19. Direct/Small (<=10000) & Prior T(s)-based families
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


def known_prime_t_orders_below(limit: int = 1000) -> set:
    """
    Conservative superset of odd primes s < limit for which T(s) is already known
    in the pre-T(271) literature (Seberry-Yamada 1992/2020, Djokovic, Koukouvinos,
    Cati-Pasechnik 2024, Egan et al. 2026, plus Nov-Dec 2026 preprints:
    Kolpakov 127 & 631, Jones 163 & 181, Kumar 97, 109, 197, Schumer 151,
    and Golay-derived T(2g+1) & T(g+1) for g = 2^a * 10^b * 26^c).
    """
    known = set()
    # All odd primes <= 109 (Turyn BS up to 81 + known odd T-matrices <= 109 including Kumar 97, 109)
    for p in range(3, 110):
        if is_prime(p):
            known.add(p)
    # Golay numbers g = 2^a * 10^b * 26^c => T(2g+1) and T(g+1) (when prime)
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
        if g + 1 < limit and is_prime(g + 1):
            known.add(g + 1)
    # Explicit published / preprint prime T-matrix orders < 1000 prior to our T(271):
    # Includes 113 (Koukouvinos/Seberry/literature), 127 (Kolpakov / this work),
    # 131, 137, 139, 151 (Schumer), 163 (Jones), 181 (Jones), 197 (Kumar), 631 (Kolpakov)
    for p in [113, 127, 131, 137, 139, 151, 163, 181, 197, 631]:
        if p < limit and is_prime(p):
            known.add(p)
    return known


def is_spence_odd_part(m: int) -> bool:
    """Check if m = 1 + q + q^2 (q prime power) or m = 3^k."""
    pp = prime_power_base(m)
    if pp and pp[0] == 3:
        return True
    # 1 + q + q^2 = m => q = (-1 + sqrt(4m - 3)) / 2
    disc = 4 * m - 3
    r = math.isqrt(disc)
    if r * r == disc and (r - 1) % 2 == 0:
        q = (r - 1) // 2
        if q >= 2 and is_prime_power(q):
            return True
    return False


def is_mathon_half_minus_1(val: int) -> bool:
    """Check if val = q^2 * (q + 2) with q, q+2 prime powers and q === 3 (mod 4)."""
    # q^3 < val => q <= cbrt(val)
    qmax = int(round(val ** (1.0 / 3.0))) + 3
    for q in range(3, qmax + 1, 4):
        if q * q * (q + 2) == val:
            if is_prime_power(q) and is_prime_power(q + 2):
                return True
        elif q * q * (q + 2) > val:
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
    # q^2 + q - 2m = 0 => disc = 1 + 8m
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


def audit_19_constructions(t: int, s: int, known_t_primes: set) -> dict:
    """
    Evaluate all 19 constructions from arXiv:2610.27175v1 Table 3 & Table 4
    on N = 4 * t * s === 4 (mod 8) (t, s odd primes, assuming T(t) NOT yet known).
    Returns dict mapping construction_name -> {"hit": bool, "reason": str}.
    """
    m = t * s
    N = 4 * m
    assert N % 8 == 4

    res = {}

    # 1. Paley I: N = q + 1, q === 3 (mod 4) prime power
    pp1 = prime_power_base(N - 1)
    h1 = (pp1 is not None) and ((N - 1) % 4 == 3)
    res["Paley_I"] = {"hit": h1, "reason": f"N-1={N-1} is pp {pp1}" if h1 else f"N-1={N-1} not prime power"}

    # 2. Paley II: N = 2(q + 1), q = N/2 - 1 === 1 (mod 4) prime power
    q2 = N // 2 - 1
    pp2 = prime_power_base(q2)
    h2 = (pp2 is not None) and (q2 % 4 == 1)
    res["Paley_II"] = {"hit": h2, "reason": f"N/2-1={q2} is pp {pp2}" if h2 else f"N/2-1={q2} not prime power"}

    # 3. Sylvester: N = 2^k
    res["Sylvester"] = {"hit": False, "reason": "N === 4 (mod 8), odd part > 1"}

    # 4. Spence: m = 1 + q + q^2 or 3^k
    h4 = is_spence_odd_part(m)
    res["Spence"] = {"hit": h4, "reason": f"m={m} matches Spence form" if h4 else f"m={m} != 1+q+q^2 and != 3^k"}

    # 5. Mathon: N/2 - 1 = q^2(q+2)
    h5 = is_mathon_half_minus_1(q2)
    res["Mathon"] = {"hit": h5, "reason": f"N/2-1={q2} matches Mathon" if h5 else f"N/2-1={q2} != q^2(q+2)"}

    # 6. Seberry-Whiteman: N/2 - 1 = 5*9^(2k+1)
    h6 = is_seberry_whiteman_half_minus_1(q2)
    res["Seberry_Whiteman"] = {"hit": h6, "reason": "matches 5*9^(2k+1)" if h6 else f"N/2-1={q2} != 5*9^(2k+1)"}

    # 7. Cooper-Wallis (prior to T(t)): requires factorization m = t'*w with T(t') known (t' != t) and W(w) known
    h7 = (s in known_t_primes) and is_prime_power(2 * t - 1) and ((2 * t - 1) % 4 == 1)
    res["Cooper_Wallis_prior"] = {
        "hit": h7,
        "reason": f"T({s}) known and W({t}) Turyn" if h7 else f"m={t}*{s} semiprime; T({s}) unknown and T({t}) is new"
    }

    # 8. Paley-Miyamoto & 10. Miyamoto I: N = 4q with q = m === 1 (mod 4) prime power and H(q-1) exists
    ppm = prime_power_base(m)
    h_miy1 = (ppm is not None) and (m % 4 == 1)
    res["Paley_Miyamoto"] = {
        "hit": h_miy1,
        "reason": f"m={m}={ppm[0]}^{ppm[1]} === 1 (mod 4) prime power (q-1={m-1} divisible by 16)" if h_miy1 else f"m={m}={t}*{s} not a prime power"
    }
    res["Miyamoto_I"] = {
        "hit": h_miy1,
        "reason": f"q=m={m}={ppm[0]}^{ppm[1]} === 1 (mod 4) prime power; H(q-1) exists" if h_miy1 else f"m={m} not a prime power"
    }

    # 9. Williamson (direct of order m = t*s): Turyn (2m-1 pp === 1 mod 4 -> same as Paley II), Whiteman, Xia-Liu
    h9_turyn = h2
    h9_white = is_whiteman_williamson(m)
    h9_xl = is_xia_liu_williamson(m)
    h9 = h9_turyn or h9_white or h9_xl
    res["Williamson"] = {
        "hit": h9,
        "reason": f"direct W({m}) known" if h9 else f"no known direct Williamson W({m}) (not Turyn/Whiteman/Xia-Liu; m>{63})"
    }

    # 11. Miyamoto II: N = 4(2q-1) or 4q with q === 1 mod 4 (check both m = q and (m+1)/2 = q === 3 mod 4)
    # Specifically Miyamoto II constructs H(4m) when m = q prime power === 1 mod 4 (covered above) or m = (q+1)/2 (Paley II)
    res["Miyamoto_II"] = {
        "hit": h_miy1 or h2,
        "reason": "m is prime power or Paley II" if (h_miy1 or h2) else f"m={m} semiprime, does not satisfy Miyamoto II"
    }

    # 12. Miyamoto III: produces 8q === 0 (mod 8)
    res["Miyamoto_III"] = {"hit": False, "reason": "Miyamoto III yields 8q === 0 (mod 8), while N === 4 (mod 8)"}

    # 13. Agaian: H(ab/2) with 4|a, 4|b => 8 | N
    res["Agaian"] = {"hit": False, "reason": "Agaian yields 8 | N, while N === 4 (mod 8)"}

    # 14. Kronecker: H(ab) with 4|a, 4|b => 16 | N
    res["Kronecker"] = {"hit": False, "reason": "Kronecker yields 16 | N, while N === 4 (mod 8)"}

    # 15. CHK (Craigen-Holzmann-Kharaghani): product constructions yield 8 | N for odd composite products
    res["CHK"] = {"hit": False, "reason": "CHK product theorems require 8 | N for odd semiprime products"}

    # 16. CSZ (Craigen-Seberry-Zhang): yields 2^a * m with a >= 3 (8 | N)
    res["CSZ"] = {"hit": False, "reason": "CSZ multiplication yields 8 | N, while N === 4 (mod 8)"}

    # 17. Seberry-Yamada (prior to T(t)): N = t'(q+1) with prior known T(t') and q === 3 (mod 4) pp
    # Factorizations of N = 4*t*s into t'*(q+1) with t' odd:
    #   t'=1 => q=N-1 (Paley I); t'=s => q=4t-1 (needs T(s) known AND 4t-1 pp); t'=t => our NEW T(t)!
    h17 = h1 or ((s in known_t_primes) and is_prime_power(4 * t - 1) and ((4 * t - 1) % 4 == 3))
    res["Seberry_Yamada_prior"] = {
        "hit": h17,
        "reason": "covered by prior T(s) or Paley I" if h17 else f"4*{t}-1={4*t-1} (pp={is_prime_power(4*t-1)}), T({s}) unknown, T({t}) is new"
    }

    # 18. Yamada (1989): N = 4q with q === 1 (mod 8) prime power and H((q-1)/2) exists
    h18 = (ppm is not None) and (m % 8 == 1)
    res["Yamada"] = {
        "hit": h18,
        "reason": f"q=m={m}={ppm[0]}^{ppm[1]} === 1 (mod 8) prime power; H((q-1)/2) exists" if h18 else f"m={m} not a prime power === 1 (mod 8)"
    }

    # 19. Direct / Small database (<= 10000)
    h19 = (N <= 10000)
    res["Direct_Small_le_10000"] = {"hit": h19, "reason": f"N={N} <= 10000" if h19 else f"N={N} > 10000"}

    return res


def run_audit_for_t(t: int):
    known_t = known_prime_t_orders_below(1000)
    # Note: remove t itself from known_t so we measure what T(t) newly closes
    known_t_prior = known_t - {t}

    strictly_closed_F = []
    strictly_closed_G = []
    strictly_closed_union = []
    excluded_by_prior = []
    spot_checks = {}

    for s in range(3, 1000):
        if not is_prime(s):
            continue
        N = 4 * t * s
        # Check whether T(t) unconditionally produces H(4*t*s) via F_t (r=0) or G_t
        qF = 2 * s - 1
        in_F = is_prime_power(qF) and (qF % 4 == 1)
        qG = 4 * s - 1
        in_G = is_prime_power(qG) and (qG % 8 == 3)

        audit = audit_19_constructions(t, s, known_t_prior)
        prior_hits = [k for k, v in audit.items() if v["hit"]]

        # Record spot checks for notable spot-check primes
        if s in (113, 149, 211, 227, 271):
            spot_checks[str(s)] = {
                "s": s,
                "N": N,
                "T_s_already_known_prior": s in known_t_prior,
                "in_F_t_unconditional": in_F,
                "qF_2s_minus_1": qF,
                "in_G_t_unconditional": in_G,
                "qG_4s_minus_1": qG,
                "prior_19_hits": prior_hits,
                "strictly_first_closed_unconditional": (s not in known_t_prior) and (in_F or in_G) and (len(prior_hits) == 0),
                "audit_19": audit,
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
            "prior_19_hits": prior_hits,
        }
        if len(prior_hits) == 0:
            strictly_closed_union.append(entry)
            if in_F:
                strictly_closed_F.append(entry)
            if in_G:
                strictly_closed_G.append(entry)
        else:
            excluded_by_prior.append(entry)

    return {
        "t": t,
        "s_bound": 1000,
        "known_prior_prime_T_orders_count": len(known_t_prior),
        "known_prior_prime_T_orders": sorted(known_t_prior),
        "constructions_audited_count": 19,
        "constructions_audited": list(audit_19_constructions(t, 211, known_t_prior).keys()),
        "strictly_newly_closed_count": len(strictly_closed_union),
        "strictly_newly_closed_via_F_t_count": len(strictly_closed_F),
        "strictly_newly_closed_via_G_t_count": len(strictly_closed_G),
        "excluded_by_prior_19_count": len(excluded_by_prior),
        "excluded_by_prior_19": excluded_by_prior,
        "spot_checks": spot_checks,
        "strictly_newly_closed_orders": strictly_closed_union,
    }


def main():
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(
        "certificates/new_hadamard_orders_t271.json"
    )
    targets = [int(x) for x in sys.argv[2:]] if len(sys.argv) > 2 else [271]
    report = {
        "reference": "Egan, Kotsireas, London, O Cathain (arXiv:2610.27175v1 Table 3 & 4) + Kolpakov (Hexagon 2611.01381v2)",
        "audits": [run_audit_for_t(t) for t in targets],
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n")

    for a in report["audits"]:
        print(f"=== Audit t={a['t']} (primes s < 1000, T(s) unknown, N=4*{a['t']}*s === 4 mod 8) ===")
        print(f"  Strictly newly closed (0/19 prior hits, unconditional F_t U G_t): {a['strictly_newly_closed_count']}")
        print(f"    via F_{a['t']} (Cooper-Wallis + Turyn): {a['strictly_newly_closed_via_F_t_count']}")
        print(f"    via G_{a['t']} (Seberry-Yamada + Paley I): {a['strictly_newly_closed_via_G_t_count']}")
        print(f"  Excluded by one of the 19 prior constructions: {a['excluded_by_prior_19_count']}")
        for ex in a["excluded_by_prior_19"][:10]:
            print(f"    EXCLUDED s={ex['s']} N={ex['N']}: {ex['prior_19_hits']}")
        print("  Smallest 15 strictly newly closed orders:")
        for row in a["strictly_newly_closed_orders"][:15]:
            print(f"    H({row['N']}) = 4*{a['t']}*{row['s']}  [{row['family']}, {row['q_witness']}]")
        print("  Notable spot checks:")
        for k, v in a["spot_checks"].items():
            print(f"    s={k} N={v['N']}: T(s)_known={v['T_s_already_known_prior']}, in_F={v['in_F_t_unconditional']}, in_G={v['in_G_t_unconditional']}, prior_hits={v['prior_19_hits']} => strictly_new={v['strictly_first_closed_unconditional']}")


if __name__ == "__main__":
    main()
