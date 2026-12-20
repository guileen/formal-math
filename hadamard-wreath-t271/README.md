# `hadamard-wreath-t271`

**Wreath-Equivariant Multiplier Lifting and Spectral Parity Dichotomy for Prime-Order $T$-Matrices and Cyclotomic Hadamard Designs**

Part of [`guileen/formal-math`](https://github.com/guileen/formal-math/tree/main/hadamard-wreath-t271) (Permanent Archive, Zenodo v1.0.2: [`10.5281/zenodo.25232966`](https://doi.org/10.5281/zenodo.25232966); Concept DOI: [`10.5281/zenodo.25216217`](https://doi.org/10.5281/zenodo.25216217)). This subproject provides zero-dependency C99 verifiers and solvers, JSON proof certificates, a Python 22-construction Table 4/7 Hadamard order auditor, Bare Lean 4.36.0 kernel checking of core arithmetic pillars and explicit witnesses (`lean/wreath_paper_master.lean` with zero Mathlib dependencies, zero `sorryAx`, and zero custom axioms), and the LaTeX manuscript (`paper/wreath_lifting_t271_hadamard.tex` / `.pdf`).

---

## Core Results Summary

We introduce **wreath-equivariant multiplier lifting** via order-3 monomial homomorphisms $\rho: U_{3m} \to S_3 \subset B_4$ fixing $T_1$ and cyclically permuting $(T_2, T_3, T_4)$ over $U_m$-subcosets. For odd $m = 2k+1$, the quadratic golden series $t_{\pm}(m) = 12m^2 \pm 6m + 1$ satisfies $3m \mid (t_{\pm}-1)$, $(1 \pm 3m)^2 + 3m^2 = t_{\pm}$, and $-1 \notin U_{3m}$ (**Odd/Even Spectral Parity Dichotomy**), halving the independent Fourier spectral equations to $\mathrm{NFREQ} = n_{\mathrm{cos}}/2$.

| Target | Subgroup / Parameters | Method | Verified Result |
|---|---|---|---|
| **$T(127)$** ($t_+(3)$) | $U_9/U_3$, $g=3$, $h=3^{14}\equiv 22$, $u_{\mathrm{sub}}=3^{42}\equiv 107 \pmod{127}$, $r=(10,3,3,3)$ | FP spectral-pruned DFS | **1,508 canonical solutions** classified (`359.97M` / `359,968,681` nodes); full $127\times 127$ integer & Lean 4 witness verified |
| **$T(271)$** ($t_-(5)$) | $U_{15}/U_5$, $g=6$, $h=6^{18}\equiv 90$, $u_{\mathrm{sub}}=6^{54}\equiv 10 \pmod{271}$, $r=(-14,5,5,5)$ | Incremental-spectrum SA & bottleneck DFS | **Independent explicit zero-collision $T(271)$** (crediting Kolpakov Nov 2026 `butson_towers`); full $271\times 271$, $H(1084)$, & Lean 4 verified |
| **$T(193)$** | $U_{12}/U_4$ ($m=4$ even, $n_{\mathrm{cos}} = n_{\mathrm{freq}} = 16$, $r=(1,8,8,8)$) | FP spectral-pruned DFS (outside Lean) | **0 solutions reported** under FP pruning (`2.957B` nodes, `134.4s`); consistent with Even-$m$ Real-Period Rigidity |
| **$T(331)$** ($t_+(5)$) | $U_{15}/U_5$, $g=3$, $h=3^{22}\equiv 203$, $u_{\mathrm{sub}}=3^{66}\equiv 64 \pmod{331}$, $r=(16,5,5,5)$ | Exact $\mathbb{Z}_{22}$ census + FP-DFS + SA (outside Lean) | **0 solutions reported for $p_1 \in \{10,9,8,7,6\}$** ($k_w \le 9$, `4.475B` nodes); `33.40B` total DFS nodes incl. partial $p_1=5$ (RequirePants found $p_1 \in \{2,3\}$ witnesses) |
| **$\mathrm{BH}(46,6)$** | $\mathbb{Z}_{23}$, $U_2$-symmetric 2-circulant | Exact $\mathbb{Z}[\zeta_6]$ MITM + SA | **Explicit verified $\mathrm{BH}(46,6)$** in norm pair $(3,43)$ (Lean 4 + exact $\mathbb{Z}[\zeta_6]$); $U_{11}$ (`46,656` states) excluded |
| **$\mathrm{BH}(86,6)$** | $\mathbb{Z}_{43}$, 2-circulant | Exact $\mathbb{Z}[\zeta_6]$ MITM + Norm-85 Thm | **Character-Twist Norm-85 Theorem** (arithmetic step in Lean) + exact $\mathbb{Z}[\zeta_6]$ $U_7$ (`2.18B`) & all 36 $U_6$ twists (`2.821T` pairs) excluded + $U_3$ near-miss $E_7=2$ |
| **$\mathrm{BH}(94,6)$** | $\mathbb{Z}_{47}$, 2-circulant | Exact $\mathbb{Z}[\zeta_6]$ | 1-bordered norm-2 obstructed (arithmetic step in Lean); $U_{23}$ (`46,656` states) exact-integer excluded |
| **Skew-$356$** | $\mathbb{Z}_{89}$, Goethals–Seidel | Galois + $B_4$ monomial audit | **Triple algebraic blockade** (three arithmetic core lemmas in Lean; DFT/representation bridge proved on paper) |

---

## 28 Incremental-Reach Hadamard Orders from $T(271)$ (22-Row Table 4/7 Audit)

Plugging the verified $T(271)$ into Cooper–Wallis / Turyn ($\mathcal{F}_{271}$) and Seberry–Yamada / Paley I ($\mathcal{G}_{271}$) yields two infinite families of real Hadamard matrices:

- $\mathcal{F}_{271} = \{\, 2 \cdot 271 \cdot (q+1)q^r : q \equiv 1 \pmod 4 \text{ prime power},\ r \ge 0 \,\}$
- $\mathcal{G}_{271} = \{\, 271 \cdot (q+1) : q \equiv 3 \pmod 4 \text{ prime power} \,\}$

Auditing $N = 4 \cdot 271 \cdot s \equiv 4 \pmod 8$ for all primes $s < 1000$ against all **22 Table 4 systematic constructions** and the **50 other odd prime $T$-matrix orders** catalogued in Egan–Kotsireas–London–Ó Catháin (`arXiv:2610.27175v3`, Dec 2026)—while crediting Kolpakov `[R19]` for independently constructing $T(271)$ (November 2026 `butson_towers`, which unlocked $\mathcal{F}_{271} \cup \mathcal{G}_{271}$) and RequirePants `[R27]` for $s \in \{211, 307, 313, 331, 421\}$—separates 16 Table 4 collisions (including $H(293{,}764) = 4\cdot 271^2$ via Miyamoto I / Yamada and a conservative syntactic `Kiyasu_Yamada` / `Kline` flag on $s = 229$) from **28 incremental-reach semiprime Hadamard orders** (**13 via $\mathcal{F}_{271}$**, **15 via $\mathcal{G}_{271}$**):

- **Smallest newly reached orders:** $H(246{,}068) = 4\cdot 271\cdot 227$ ($\mathcal{G}_{271}, q=907$), $H(304{,}604) = 4\cdot 271\cdot 281$ ($\mathcal{G}_{271}, q=1123$), $H(317{,}612) = 4\cdot 271\cdot 293$ ($\mathcal{G}_{271}, q=1171$), $H(397{,}828) = 4\cdot 271\cdot 367$ ($\mathcal{F}_{271}, q=733$), $H(467{,}204) = 4\cdot 271\cdot 431$ ($\mathcal{G}_{271}, q=1723$), ...
- **Full list of 28 orders ($s < 1000$):**
  `227, 281, 293, 367, 431, 439, 467, 499, 503, 563, 577, 587, 593, 601, 607, 617, 619, 661, 691, 701, 727, 743, 797, 811, 827, 829, 937, 983`
  (largest in range: $H(1{,}065{,}572) = 4\cdot 271\cdot 983$ via $\mathcal{G}_{271}, q=3931$).

See [`certificates/new_hadamard_orders_t271.json`](certificates/new_hadamard_orders_t271.json) and [`scripts/audit_new_hadamard_orders.py`](scripts/audit_new_hadamard_orders.py) for the complete 22-construction Table 4/7 audit output.

---

## Verification Scope & Trust Boundary

Verification in this directory spans three distinct trust tiers:

1. **Bare Lean 4.36.0 (`lean/wreath_paper_master.lean`):** Kernel-checks pure-multiplier arithmetic deadlock lemmas (Theorem 1), spectral-parity index divisibilities (Theorem 2), three Skew-356 arithmetic core steps, $n \equiv 2 \pmod 4$ / Norm-85 arithmetic obstructions for $\mathrm{BH}(2p,6)$, and exact integer PAF/row-sum/wreath equations for the explicit witnesses $T(127)$, $T(271)$, and $\mathrm{BH}(46,6)$. Lean does **not** formalize DFT/representation-theoretic bridge lemmas mapping matrix designs to those integer equations, floating-point DFS exclusions, $\mathbb{Z}[\zeta_6]$ MITM exclusions, or the Hadamard order audit.
2. **Exact Integer C99 Verifiers & $\mathbb{Z}[\zeta_6]$ MITM:** Standalone $64$-bit integer verifiers check all $t(t-1)$ off-diagonal inner products of unreduced $T(127)$, $T(271)$, and Cooper–Wallis $H(1084)$, and exact $\mathbb{Z}[\zeta_6]$ integer arithmetic checks $\mathrm{BH}(46,6)$ and executes the $\mathrm{BH}(46/86/94,6)$ MITM exclusions.
3. **Floating-Point Spectral-Pruned DFS & Literature Order Audit:** The $T(127)$ classification and the $T(193)$ / $T(331)$ DFS exclusions evaluate Fourier suffix bounds in IEEE-754 `double` with conservative tolerance $\varepsilon_{\mathrm{tol}} = 10^{-4}$ (outside Lean, with no proof-tree replay or interval arithmetic), and `scripts/audit_new_hadamard_orders.py` encodes a syntactic Python audit against the December 2026 `arXiv:2610.27175v3` Table 4/7 literature snapshot.

---

## One-Click Verification (`make verify`)

All verification targets run purely on CPU (`CUDA_VISIBLE_DEVICES=""`) with standard `gcc`, `python3`, `make`, and Lean 4.36.0 (`lean`, auto-detected from `/usr/local/bin/lean` or `PATH`):

```bash
CUDA_VISIBLE_DEVICES="" make verify
```

Individual targets:

- **`make verify-c`**: Compiles all 11 C99 sources under `-std=c99 -O3 -Wall` with zero warnings and zero external libraries (beyond standard C/POSIX threads and `libm`), runs the standalone exact-integer witness verifiers for `T(127)`, `T(271)` + `H(1084)`, and `BH(46,6)`, re-runs `audit_new_hadamard_orders.py` and asserts exact match with `certificates/new_hadamard_orders_t271.json` (28 incremental-reach orders: 13 $\mathcal{F}_{271}$, 15 $\mathcal{G}_{271}$), and verifies that all 9 JSON certificate files parse cleanly with all recorded checks passing.
- **`make verify-lean`**: Compiles `lean/wreath_paper_master.lean` directly with Bare Lean 4.36.0 (~55–80 s on CPU) and asserts that `'wreath_paper_master_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]` with zero `sorryAx`.
- **`make verify-t127-search`**: Re-runs `./build/t_wreath_family_sweep build/t127_repro.json --t127-only`, reproducing the `T(19)` (`2,484` solutions) positive control and full `T(127)` $U_9/U_3$ DFS classification (`1,508` canonical solutions across `359,968,681` nodes in ~8 s).
- **`make clean`**: Removes `build/` and LaTeX auxiliary files.

Note that `make verify` does **not** run the standalone `t127_monomial_mitm` DFS binary (~25 s, machine-dependent); to reproduce the full `T(127)` `$B_4$` monomial scan, run `./build/t127_monomial_mitm build/t127_cert.json`.

### Optional Full Solver & Paper Build

To re-run the multi-threaded search/exclusion campaigns (writing to `build/` so tracked certificates remain untouched; `./build/t127_monomial_mitm` completes `t=19` and `t=67` positive controls plus exact `3,230`-candidate / `1,508`-solution `T(127)` classification in ~20–25 s):

```bash
./build/t127_monomial_mitm build/t127_cert.json
./build/t_wreath_family_sweep build/t_wreath_wave2_cert.json
./build/t331_exact_snipe build/t331_wave3_cert.json 480 300 5
./build/skew356_monomial_audit build/skew356_cert.json
./build/bh46_6_szollosi build/bh46_6_cert.json
./build/bh86_94_twisted_probe build/bh86_94_cert.json
```

To compile the LaTeX manuscript (requires Tectonic or a standard TeX Live installation):

```bash
cd paper && tectonic wreath_lifting_t271_hadamard.tex
# or: pdflatex -interaction=nonstopmode wreath_lifting_t271_hadamard.tex && pdflatex -interaction=nonstopmode wreath_lifting_t271_hadamard.tex
```

---

## Repository Structure

```text
hadamard-wreath-t271/
├── CITATION.cff
├── LICENSE
├── Makefile
├── README.md
├── c_verifiers/
│   ├── bh46_6_szollosi.c
│   ├── bh86_94_twisted_probe.c
│   ├── bh86_u3_bh94_skew_sniper.c
│   ├── skew356_monomial_audit.c
│   ├── t127_monomial_mitm.c
│   ├── t331_exact_snipe.c
│   ├── t_wreath_family_sweep.c
│   ├── t_wreath_sniper_wave2b.c
│   ├── verify_bh46_witness.c
│   ├── verify_t127_witness.c
│   └── verify_t271_witness.c
├── scripts/
│   └── audit_new_hadamard_orders.py
├── certificates/
│   ├── bh46_6_cert.json
│   ├── bh86_94_cert.json
│   ├── bh86_94_wave2b_snipe.json
│   ├── new_hadamard_orders_t271.json
│   ├── skew356_cert.json
│   ├── t127_cert.json
│   ├── t331_wave3_cert.json
│   ├── t_wreath_wave2_cert.json
│   └── t_wreath_wave2b_snipe.json
├── lean/
│   ├── lean_verify.log
│   └── wreath_paper_master.lean
└── paper/
    ├── wreath_lifting_t271_hadamard.pdf
    └── wreath_lifting_t271_hadamard.tex
```

---

## Licensing

- **Code (`c_verifiers/`, `scripts/`, `lean/`, `Makefile`)**: Licensed under the **MIT + NO CLAUDE License (`MITNC-1.0`)** (see [`LICENSE`](LICENSE)).
- **Manuscript & Certificate Data (`paper/`, `certificates/`)**: Licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)**.

---

## Citation

See [`CITATION.cff`](CITATION.cff), or cite in BibTeX as:

```bibtex
@misc{gui2026wreath,
  author       = {Lin Gui},
  title        = {Wreath-Equivariant Multiplier Lifting and Spectral Parity Dichotomy for Prime-Order {$T$}-Matrices and Cyclotomic Hadamard Designs},
  year         = {2026},
  version      = {v1.0.2},
  doi          = {10.5281/zenodo.25232966},
  howpublished = {GitHub repository \texttt{guileen/formal-math/hadamard-wreath-t271}},
  url          = {https://github.com/guileen/formal-math/tree/main/hadamard-wreath-t271},
  email        = {guileen@gmail.com}
}
```
