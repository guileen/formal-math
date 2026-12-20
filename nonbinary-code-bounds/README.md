# nonbinary-code-bounds

**31 exact rational Farkas upper-bound improvements over Brouwer's published ternary ($q=3$), quaternary ($q=4$), and quinary ($q=5$) code tables, with Bare Lean 4.36.0-checked Farkas cut-system refutations and algebraic norm lemmas.**

Repository path: [`https://github.com/guileen/formal-math/tree/main/nonbinary-code-bounds`](https://github.com/guileen/formal-math/tree/main/nonbinary-code-bounds) · Permanent Archive (Zenodo v1.0.2): [`10.5281/zenodo.25232966`](https://doi.org/10.5281/zenodo.25232966) (Concept DOI: [`10.5281/zenodo.25216217`](https://doi.org/10.5281/zenodo.25216217))

---

## One-Command Verification

No Mathlib, no GPU, and no third-party Python packages are required to independently verify every single result:

```bash
# 1. Bare Lean 4.36.0 kernel check, no custom axioms (42 theorems: 11 integer algebraic norm lemmas + 31 conditional Farkas refutations, ~10 s)
lean lean/qary_farkas_master.lean

# 2. Standalone pure-Python (fractions.Fraction) blind verification of all 59 exact certificates + U_s dependency DAG (~1s)
python3 scripts/verify_all_certs.py
```

The zero-dependency reproduction covers exactly the two commands above (Lean `qary_farkas_master.lean` + `verify_all_certs.py`, 59/59 certificates). Re-running the full cutting-plane sweeps (`scripts/*_sweep.py`, `scripts/*_intproj_lp.py`) additionally requires compiling the C99 pricers in `c_pricer/` into `lib*_pricer.so` (loaded via `ctypes`).

Expected Lean audit: exit code `0`, **0 warnings**, **0 Mathlib**, **0 `sorryAx`**, **0 `Classical.choice`**, **0 custom axioms** (every theorem depends solely on `[propext, Quot.sound]` or no axioms at all).

### Verification Scope & Trust Boundary

- **What Bare Lean 4 checks:** `lean/qary_farkas_master.lean` proves (i) 11 integer algebraic norm lemmas (Eisenstein $\Z[\zeta_3]$, quaternary odd-$M$ parity, and quintic $\Z[\zeta_5]$ Galois-orbit AM–GM identities), (ii) all exact Krawtchouk values, $\rho_N(M)$ defects, norm floors, and shortening-capacity RHS values via `decide`, and (iii) the 31 **conditional Farkas refutations** showing that each active linear cut system `hC1..hC_k` plus `hsum` ($\sum X_i = (M-1)S$) implies `False`.
- **What is proved on paper and verified in Python:** The code-to-cut bridge (showing that any $(n, M, d)_q$ code satisfies the MacWilliams/Krawtchouk relation, subgroup-averaged Poisson summation inequalities, cyclotomic norm floors, and shortening-capacity cuts) is proved mathematically in `paper/main.tex` (Sections 2–3). `scripts/verify_all_certs.py` independently reconstructs every Krawtchouk matrix, $\F_q$/$\F_2$-subspace span, linear-independence check, Farkas combination, and the acyclic $U_s$ dependency DAG (25 zero-capacity self-contained records, 5 cascading strictly from earlier records in this repo, and 1 using Brouwer's published exact bound $A_3(7,4)=33$). Formalizing the code-to-cut bridge itself in Bare Lean 4 is left for future work.
- **Certificate breakdown (59 total):** `certificates/*.json` contains the **31 Brouwer record breaks** listed below plus **28 auxiliary non-record sweep certificates** (intermediate entries beating the classical Delsarte LP floor during the sweep, e.g., `A3(8,3)_M340` giving `new_ub=339` vs. Brouwer's tighter `333`). Only the 31 record-breaking entries are claimed as improvements over Brouwer's tables.

---

## Summary of 31 New Upper Bounds vs. Brouwer's Tables

### 1. Ternary Codes $A_3(n, d)$ — 8 Improvements (`ternary-1.html`)

| $(n, d)$ | Excluded $M$ | Delsarte LP | Brouwer UB | **New UB** | $\Delta_{\text{Brouwer}}$ | Cuts | Self-Contained? | Key Algebraic / Structural Cuts |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| $(9,3)$ | $921$ | $937.29$ | $937$ | **$920$** | $-17$ | 7 | Yes | `coord_int_t5`, `zerosum_t4`, `simplex4` |
| $(10,3)$ | $2747$ | $2811.86$ | $2808$ | **$2746$** | $-62$ | 8 | No (casc. $U_1=920$) | **Eisenstein decisive**, `cap_s1_U920` |
| $(11,3)$ | $6989$ | $7029.64$ | $7029$ | **$6988$** | $-41$ | 9 | Yes | **Eisenstein decisive**, **Golay $[11,5,6]_3$** |
| $(14,3)$ | $153420$ | $153527.40$ | $153527$ | **$153419$** | $-108$ | 12 | Yes | `coord_int_t8`, `c_dual_t6` |
| $(15,3)$ | $434677$ | $434815.36$ | $434815$ | **$434676$** | $-139$ | 13 | Yes | **Extended Golay $[12,6,6]_3$**, `coord_int_t9` |
| $(10,4)$ | $888$ | $937.29$ | $891$ | **$887$** | $-4$ | 7 | No ($U_3=33$) | `cap_s3_U33`, `coord_int_t5` |
| $(12,5)$ | $1547$ | $1562.14$ | $1557$ | **$1546$** | $-11$ | 8 | Yes | Eisenstein active ($k=4,5,11,12$), `zerosum_t4` |
| $(16,5)$ | $77195$ | $77217.92$ | $77217$ | **$77194$** | $-23$ | 12 | Yes | `coord_int_t7`, `simplex4_rep2` |

### 2. Quaternary Codes $A_4(n, d)$ — 13 Improvements (`quaternary-1.html`)

| $(n, d)$ | Excluded $M$ | Delsarte LP | Brouwer UB | **New UB** | $\Delta_{\text{Brouwer}}$ | Cuts | Self-Contained? | Key Algebraic / Structural Cuts |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| $(6,3)$ | $172$ | $179.20$ | $176$ | **$171$** | $-5$ | 4 | Yes | `coord_m6`, `c_dual_m3` (odd $\mathbb{F}_2$-dim) |
| $(7,3)$ | $585$ | $614.40$ | $596$ | **$584$** | $-12$ | 5 | Yes | `coord_m8`, `simplex5` |
| $(8,3)$ | $2250$ | $2340.57$ | $2340$ | **$2249$** | $-91$ | 6 | No (casc. $U_1=584$) | `cap_s1_U584`, `coord_m10` |
| $(9,3)$ | $8984$ | $9362.29$ | $9344$ | **$8983$** | $-361$ | 7 | No (casc. $U_1=2249$) | `cap_s1_U2249`, **Hexacode $[6,3,4]_4$** |
| $(10,3)$ | $30247$ | $30427.43$ | $30427$ | **$30246$** | $-181$ | 8 | Yes | **Odd-$M$ parity decisive**, `zerosum_f4_t5` |
| $(11,3)$ | $108468$ | $109226.67$ | $109226$ | **$108467$** | $-759$ | 9 | Yes | `primal_coord_m8`, `c_dual_m5` |
| $(12,3)$ | $416455$ | $419430.40$ | $419430$ | **$416454$** | $-2976$ | 10 | Yes | **Hexacode$\times 2$**, `c_dual_m5`, `c_dual_m7` |
| $(8,4)$ | $585$ | $614.40$ | $596$ | **$584$**<sup>‡</sup> | $-12$ | 5 | Yes | `coord_m8`, `c_dual_m5` |
| $(9,4)$ | $2250$ | $2340.57$ | $2314$ | **$2249$**<sup>‡</sup> | $-65$ | 6 | No (casc. $U_1=584$) | `cap_s1_U584`, `coord_m10` |
| $(11,4)$ | $30248$ | $30427.43$ | $30427$ | **$30247$**<sup>†</sup> | $-180$ | 8 | Yes | **Hexacode**, `zerosum_f4_t5` |
| $(12,4)$ | $108506$ | $109226.67$ | $109226$ | **$108505$**<sup>†</sup> | $-721$ | 9 | Yes | `bin_ham7_f4_m8`, `primal_coord_m10` |
| $(11,5)$ | $6214$ | $6241.52$ | $6241$ | **$6213$** | $-28$ | 7 | Yes | `coord_m10`, `simplex5_sum2` |
| $(12,5)$ | $20767$ | $20852.36$ | $20852$ | **$20766$** | $-86$ | 8 | Yes | Odd-$M$ parity active ($k=5,9,12$), **Hexacode**, `coord_primal_m12` |

<sup>†</sup> Superseded via puncturing $A_q(n,d) \le A_q(n-1,d-1)$: $A_4(11,4) \le A_4(10,3) \le 30246$ and $A_4(12,4) \le A_4(11,3) \le 108467$; the LP certificates are reported as an independent check. <sup>‡</sup> Also implied by puncturing from the $(n-1,d-1)$ row of this table.

### 3. Quinary Codes $A_5(n, d)$ — 10 Improvements (`5ary-1.html`)

| $(n, d)$ | Excluded $M$ | Delsarte LP | Brouwer UB | **New UB** | $\Delta_{\text{Brouwer}}$ | Cuts | Self-Contained? | Key Algebraic / Structural Cuts |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| $(7,3)$ | $2240$ | $2291.67$ | $2291$ | **$2239$** | $-52$ | 5 | Yes | `coord_int_t4`, `block_w2_t2` |
| $(8,3)$ | $9588$ | $9672.62$ | $9672$ | **$9587$** | $-85$ | 6 | Yes | **1-D orbit ($\rho_5=6$)**, `simplex6`, `rs5_k3` |
| $(9,3)$ | $43576$ | $44642.86$ | $44642$ | **$43575$** | $-1067$ | 7 | Yes | **Galois AM–GM floor ($k=5,6,9$)**, **Hamming $[6,4,3]_5$** |
| $(10,3)$ | $209888$ | $217013.89$ | $217013$ | **$209887$** | $-7126$ | 8 | Yes | `coord_int_t7`, `c_primal_t6` |
| $(11,3)$ | $1046140$ | $1085069.44$ | $1085053$ | **$1046139$** | $-38914$ | 9 | No (casc. $U_1=209887$) | `cap_s1_U209887`, `c_dual_t5` |
| $(8,4)$ | $2240$ | $2291.67$ | $2291$ | **$2239$**<sup>‡</sup> | $-52$ | 5 | Yes | `coord_int_t4`, `block_w2_t2` |
| $(9,4)$ | $9584$ | $9672.62$ | $9672$ | **$9583$** | $-89$ | 6 | Yes | `zerosum_t4`, `rs5_k3`, `simplex6` |
| $(10,4)$ | $43562$ | $44642.86$ | $44642$ | **$43561$** | $-1081$ | 7 | Yes | **MDS $[6,3,4]_5$**, **Hamming $[6,4,3]_5$** |
| $(11,4)$ | $209887$ | $217013.89$ | $217013$ | **$209886$** | $-7127$ | 8 | Yes | `coord_int_t7`, `c_primal_t6` |
| $(11,5)$ | $43562$ | $44642.86$ | $44379$ *(GST06 SDP)* | **$43561$**<sup>‡</sup> | $-818$ | 7 | Yes | **MDS $[6,3,4]_5$**, **Hamming $[6,4,3]_5$** |

<sup>‡</sup> Also implied by puncturing from the $(n-1,d-1)$ row of this table.

---

## Directory Layout

- `CITATION.cff` & `LICENSE` — Software/article citation metadata (CFF 1.2.0) and MITNC-1.0 / CC BY 4.0 dual licensing.
- `lean/qary_farkas_master.lean` — Self-contained Bare Lean 4.36.0 master proof (3,146 lines, 42 audited theorems: 11 integer norm lemmas + 31 conditional Farkas refutations).
- `lean/lean_verify.log` — Captured `lean` compilation and `#print axioms` audit output.
- `certificates/` — Exact rational JSON Farkas certificates for `q = 3, 4, 5` (59 certificates total: 31 Brouwer record breaks + 28 auxiliary LP-floor sweep certificates).
- `scripts/verify_all_certs.py` — Standalone Python 3 stdlib (`fractions.Fraction`) blind verifier with explicit $U_s$ dependency DAG checking.
- `scripts/` & `c_pricer/` — Full LP cutting-plane sweep scripts, C99 basis-swap subspace pricers, and Lean certificate generator.
- `paper/main.tex` — Complete arXiv-ready LaTeX manuscript (`math.CO` / `cs.IT`).
- `BROUWER_SUBMISSION_EMAIL.txt` — Ready-to-send update email for Andries Brouwer (`aeb@cwi.nl`).

---

## Licensing

- **Code (`c_pricer/`, `scripts/`, `lean/`)**: Licensed under the **MIT + NO CLAUDE License (`MITNC-1.0`)** (see [`LICENSE`](LICENSE)).
- **Manuscript & Certificate Data (`paper/`, `certificates/`)**: Licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)**.

---

## Citation

See [`CITATION.cff`](CITATION.cff), or cite in BibTeX as:

```bibtex
@misc{gui2026nonbinary,
  author       = {Lin Gui},
  title        = {Integer Projections, Galois-Orbit Cyclotomic Norm Obstructions, and Lean-Checked Farkas Refutations for Non-Binary Codes},
  year         = {2026},
  version      = {v1.0.2},
  doi          = {10.5281/zenodo.25232966},
  howpublished = {GitHub repository \texttt{guileen/formal-math/nonbinary-code-bounds}},
  url          = {https://github.com/guileen/formal-math/tree/main/nonbinary-code-bounds},
  email        = {guileen@gmail.com}
}
```
