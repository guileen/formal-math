# formal-math

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25232966.svg)](https://doi.org/10.5281/zenodo.25232966)
[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0-red.svg)](LICENSE)

**Machine-checked algebraic obstructions, rational Farkas refutations, explicit frontier constructions, and Bare Lean 4.36.0 kernel verifications.**

Repository: [`https://github.com/guileen/formal-math`](https://github.com/guileen/formal-math) · Permanent Archive (v1.0.2): [`10.5281/zenodo.25232966`](https://doi.org/10.5281/zenodo.25232966) · Concept DOI (all versions): [`10.5281/zenodo.25216217`](https://doi.org/10.5281/zenodo.25216217)

---

## Subprojects Overview

| Subproject | Domain | Headline Results | Bare Lean 4.36.0 Verification | Manuscript & Entry |
| :--- | :--- | :--- | :--- | :--- |
| **`nonbinary-code-bounds/`** | Non-Binary Coding Theory ($A_q(n,d)$, $q \in \{3,4,5\}$) | **31 new upper bounds** over Brouwer's published tables (**8 ternary** + **13 quaternary** + **10 quinary**) via the **Galois-Orbit AM–GM Cyclotomic Norm Theorem** and half-dimension **$\mathbb{F}_2$-subgroup averaging**, including beating Gijswijt–Schrijver–Tanaka's SDP bound on $A_5(11,5)$ ($44379 \to 43561$, via puncturing from $A_5(10,4)$) and Lang–Quistorff–Schneider on $A_5(11,3)$ ($1085053 \to 1046139$); blind-checked by `verify_all_certs.py` with `U_s` DAG provenance | `lean/qary_farkas_master.lean` (**42 theorems**: 31 conditional Farkas cut-system refutations + 11 integer algebraic norm lemmas; code-to-cut bridge proved on paper & checked in Python; `~10 s`, `0` warnings, `0` `sorryAx`, `0` `Classical.choice`, `[propext, Quot.sound]`) | [Directory](https://github.com/guileen/formal-math/tree/main/nonbinary-code-bounds) · [PDF (9 pp.)](https://github.com/guileen/formal-math/blob/main/nonbinary-code-bounds/paper/main.pdf) |
| **`hadamard-wreath-t271/`** | Algebraic Combinatorics / Hadamard Matrices & Cyclotomic Designs | **Independent explicit zero-collision $T(271)$** & $H(1084)$ via $U_{15}/U_5$ wreath lifting (crediting Kolpakov Nov 2026 `butson_towers`), reaching **28 incremental-reach semiprime Hadamard orders** ($s < 1000$, under the 22-construction Table 4/7 audit of Egan et al. `arXiv:2610.27175v3`); **1,508** canonical $T(127)$ via `359.97M`-node FP-DFS; FP-DFS exclusions for **$T(193)$** (`2.957B` nodes) & **$T(331)$** $k_w \le 9$ (`4.475B` nodes); explicit $\mathrm{BH}(46,6)$, $\mathrm{BH}(86,6)$ Norm-85 & exact $\mathbb{Z}[\zeta_6]$ MITM, & Skew-356 triple blockade | `lean/wreath_paper_master.lean` (**Master theorem**: core arithmetic pillars for all 4 theorems + explicit $T(127)$, $T(271)$, $\mathrm{BH}(46,6)$ witnesses; DFT bridges, FP-DFS exclusions, & Table 4/7 audit sit outside Lean; `~55–80 s`, `0` warnings, `0` `sorryAx`, `0` custom axioms, `[propext, Classical.choice, Quot.sound]`) | [Directory](https://github.com/guileen/formal-math/tree/main/hadamard-wreath-t271) · [PDF (15 pp.)](https://github.com/guileen/formal-math/blob/main/hadamard-wreath-t271/paper/wreath_lifting_t271_hadamard.pdf) |
| **`erdos-128-sparse-halves/`** | Extremal Graph Theory (Erdős Problem #128) | **Unconditional all-finite-$n$ ($N_0 = 1$) bound $e(G[U]) \le (51/2000)n^2 = 0.0255n^2$** across 100.0% of $[0, 1/2]$ (strictly improving $100/3901$, $1/39$, Razborov's asymptotic $27/1024$, and $2/75$) via 2-colored 6-vertex homomorphism flag algebras (1,031 types, 63 PSD blocks), 112 exact two-vertex exclusion witnesses, and 13 contiguous exact `Fraction` Farkas+SOS slices (9,148 active terms; blind-checked by `verify_erdos128_v29.py`) | `lean/Erdos128_v29.lean` (concave rounding, bilateral block-swap, analytic wings, 16-interval zero-gap stitching, abstract 1,031-simplex Farkas lemma, and 13,403 kernel-checked scaled simplex coordinates; Bare Lean 4.37.0, `~6 s`, `0` `sorryAx`, `0` custom axioms) | [Directory](https://github.com/guileen/formal-math/tree/main/erdos-128-sparse-halves) · [PDF (7 pp.)](https://github.com/guileen/formal-math/blob/main/erdos-128-sparse-halves/paper/erdos128_sparse_halves.pdf) |
| **`conway-99-no-involution/`** | Algebraic Graph Theory (Conway's 99-Graph $\mathrm{srg}(99,14,1,2)$) | **Unconditional nonexistence of order-2 automorphisms** ($|\mathrm{Aut}(\Gamma)|$ odd $\implies \mathrm{Aut}(\Gamma) \subseteq \{\{1\}, \mathbb{Z}_3^{\mathrm{fpf}}\}$) via $(f=1, m=49, e_{\mathrm{int}}=7)$ spectral lock, coupled $42 \times 42$ $K_{2,2}$ pairing ($n_A + n_B + n_C = 21$), and 4-gate differentially audited multi-GPU branch-and-bound across `77,206,998` canonical pairs and **`10,366,148,996,727` DFS nodes** (`27/27` Type A + `428/428` Type B + `64/64` shards / `2,581` hardness-sorted Pure Type C orbits, `0` solutions; blind-checked by `verify_conway99_z2_closure.py`) | `lean/conway99_*_rigidity.lean` + `conway99_wave7_world_record.lean` (109 theorems: all odd $f \in [3,97]$ exclusions, Kneser parity, $105$ $F_{16}$ masks, $840+840$ $G$-transitivity, $76$-orbit $E_{\mathrm{rest}}$ pigeonhole, Dual-$p_k$ $40$-orbit $P$-graph & Rearrangement-Inequality hardness soundness; `0` `sorryAx`, `0` `native_decide`, `0` custom axioms) | [Directory](https://github.com/guileen/formal-math/tree/main/conway-99-no-involution) · [PDF (12 pp.)](https://github.com/guileen/formal-math/blob/main/conway-99-no-involution/paper/conway99_no_involution.pdf) |

---

## Verification Tiers & Trust Boundary

Every result published in this monorepo is categorized by three explicit verification tiers:

1. **Tier 1 — Zero-Mathlib Bare Lean 4.36.0 Kernel Checking:** Core integer algebraic norm lemmas, conditional Farkas cut-system refutations (`qary_farkas_master.lean`), Hadamard arithmetic obstructions, and explicit $T(127)$, $T(271)$, and $\mathrm{BH}(46,6)$ witness equations compile directly with stock `lean` (**no Mathlib**, **zero `sorryAx`**, **zero custom axioms**, **zero warnings**). Code-to-cut and DFT/representation bridge lemmas are proved in the manuscripts rather than Lean.
2. **Tier 2 — Standalone Exact Rational / Integer Verifiers:** Zero-dependency pure Python (`fractions.Fraction`, including shortening-capacity `U_s` provenance checks in `verify_all_certs.py`) and 64-bit integer C99 checkers verify all 59 LP/Farkas certificates, full unreduced matrix orthogonality of $T(127)$, $T(271)$, $H(1084)$, and exact $\mathbb{Z}[\zeta_6]$ arithmetic / MITM exclusions for $\mathrm{BH}(46/86/94,6)$.
3. **Tier 3 — Optional FP-Pruned DFS & Literature Order Audit:** The $T(127)$, $T(193)$, and $T(331)$ wreath DFS counts use IEEE-754 `double` spectral pruning ($\varepsilon_{\mathrm{tol}}=10^{-4}$, outside Lean with no interval-arithmetic replay), and `audit_new_hadamard_orders.py` runs a syntactic Python audit against the December 2026 `arXiv:2610.27175v3` Table 4/7 snapshot.

---

## One-Command Reproduction & Lean 4 Verification

### 1. `nonbinary-code-bounds/`

```bash
cd nonbinary-code-bounds

# Bare Lean 4.36.0 verification (42 theorems: 31 conditional Farkas refutations + 11 algebraic norm lemmas):
lean lean/qary_farkas_master.lean

# Zero-dependency Python fractions.Fraction blind check (59 certificates + U_s DAG provenance):
python3 scripts/verify_all_certs.py
```

### 2. `hadamard-wreath-t271/`

```bash
cd hadamard-wreath-t271

# Full C99 witness verification (T(127), T(271)+H(1084), BH(46,6)), 22-construction Table 4/7 Hadamard audit, and Bare Lean 4 check:
CUDA_VISIBLE_DEVICES="" make verify

# Optional: reproduce T(19) positive control & full T(127) U_9/U_3 DFS classification (~8 s):
CUDA_VISIBLE_DEVICES="" make verify-t127-search

# Or run Bare Lean 4.36.0 verification directly (~55-80 s):
lean lean/wreath_paper_master.lean
```

### 3. `erdos-128-sparse-halves/`

```bash
cd erdos-128-sparse-halves

# Bare Lean 4.37.0 verification (~6 s, 0 sorryAx, 0 custom axioms):
lean lean/Erdos128_v29.lean

# Zero-dependency Python fractions.Fraction blind check (13/13 slices, 9,148 terms):
python3 scripts/verify_erdos128_v29.py
```

### 4. `conway-99-no-involution/`

```bash
cd conway-99-no-involution

# Zero-dependency SHA-256 manifest, 64-shard closure, and Bare Lean 4 hygiene check:
python3 scripts/verify_conway99_z2_closure.py

# Re-compile all 7 Bare Lean 4 proof modules from scratch (109 theorems, 0 sorryAx, 0 native_decide):
make verify-lean LEAN=/path/to/lean
```

---

## Citation & Licensing

- **Author / Maintainer:** Lin Gui (`guileen@gmail.com`)
- **Permanent Archive (Zenodo v1.0.2):** [`10.5281/zenodo.25232966`](https://doi.org/10.5281/zenodo.25232966) (Concept DOI, all versions: [`10.5281/zenodo.25216217`](https://doi.org/10.5281/zenodo.25216217))
- **Code & Lean Proofs:** MIT + NO CLAUDE License (`MITNC-1.0`, `LicenseRef-MITNC-1.0`; see [`LICENSE`](LICENSE))
- **Manuscripts & Certificate Data (`*/paper/`, `*/certificates/`):** CC BY 4.0 (see [`LICENSE-CONTENT`](LICENSE-CONTENT))
