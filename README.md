# formal-math

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25216218.svg)](https://doi.org/10.5281/zenodo.25216218)

**Machine-checked combinatorial bounds, algebraic obstructions, explicit frontier constructions, and Bare Lean 4.36.0 formalizations.**

Repository: [`https://github.com/guileen/formal-math`](https://github.com/guileen/formal-math) · Permanent Archive (v1.0.0): [`10.5281/zenodo.25216218`](https://doi.org/10.5281/zenodo.25216218)

---

## Subprojects Overview

| Subproject | Domain | Headline Results | Bare Lean 4.36.0 Verification | Manuscript & Entry |
| :--- | :--- | :--- | :--- | :--- |
| **`nonbinary-code-bounds/`** | Non-Binary Coding Theory ($A_q(n,d)$, $q \in \{3,4,5\}$) | **31 new world records** over Brouwer's published tables (**8 ternary** + **13 quaternary** + **10 quinary**) via the **Galois-Orbit AM–GM Cyclotomic Norm Theorem** and half-dimension **$\mathbb{F}_2$-subgroup averaging**, including beating Gijswijt–Schrijver–Tanaka's SDP bound on $A_5(11,5)$ ($44379 \to 43561$) and Lang–Quistorff–Schneider on $A_5(11,3)$ ($1085053 \to 1046139$) | `lean/qary_farkas_master.lean` (**42 theorems**: 31 Farkas refutations + 11 algebraic norm lemmas; `19.24 s`, `0` warnings, `0` `sorryAx`, `0` `Classical.choice`, `[propext, Quot.sound]`) | [Directory](https://github.com/guileen/formal-math/tree/main/nonbinary-code-bounds) · [PDF (9 pp.)](https://github.com/guileen/formal-math/blob/main/nonbinary-code-bounds/paper/main.pdf) |
| **`hadamard-wreath-t271/`** | Algebraic Combinatorics / Hadamard Matrices & Cyclotomic Designs | **First explicit zero-collision $T(271)$** & $H(1084)$ via $U_{15}/U_5$ wreath lifting unlocking **32 strictly first-closed semiprime Hadamard orders** ($s < 1000$, audited against all 19 constructions of Egan et al. 2026); **1,508** canonical $T(127)$ classified; **$T(193)$** $U_{12}/U_4$ exhaustive exclusion (`2.957B` nodes); **$T(331)$** $k_w \le 9$ exhaustive impossibility across **`4.475B` nodes** (`33.40B` total DFS nodes); explicit $\mathrm{BH}(46,6)$, $\mathrm{BH}(86,6)$ Norm-85 Theorem, & Skew-356 triple blockade | `lean/wreath_paper_master.lean` (**Master theorem** across all 4 algebraic pillars + $T(127)$, $T(271)$, $\mathrm{BH}(46,6)$ witnesses; `79.82 s`, `0` warnings, `0` `sorryAx`, `0` custom axioms, `[propext, Classical.choice, Quot.sound]`) | [Directory](https://github.com/guileen/formal-math/tree/main/hadamard-wreath-t271) · [PDF (14 pp.)](https://github.com/guileen/formal-math/blob/main/hadamard-wreath-t271/paper/wreath_lifting_t271_hadamard.pdf) |

---

## Core Verification Philosophy

Every result published in this monorepo adheres to three strict standards:

1. **Exact Integer / Rational Certification:** Floating-point solvers and heuristic searches are treated strictly as untrusted oracles. Every refutation or construction is exported as an exact integer or rational certificate and independently re-verified from scratch (pure Python `fractions.Fraction` or standalone 64-bit integer C99 verifiers).
2. **Zero-Mathlib Bare Lean 4.36.0 Kernel Checking:** All headline theorems and algebraic obstruction lemmas compile directly with stock `lean` (**no Mathlib**, **zero `sorryAx`**, **zero custom axioms**, **zero warnings**).
3. **One-Command CPU-Only Reproducibility:** Full third-party verification requires only stock Lean 4.36.0 (pinned via `lean-toolchain`), Python 3 standard library, and `gcc` (C99), running cleanly on CPU with `< 2 GiB` RAM.

---

## One-Command Reproduction & Lean 4 Verification

### 1. `nonbinary-code-bounds/`

```bash
cd nonbinary-code-bounds

# Bare Lean 4.36.0 verification (42 theorems: 31 world records + 11 algebraic norm lemmas, ~19s):
lean lean/qary_farkas_master.lean

# Zero-dependency Python fractions.Fraction blind check of all 59 exact certificates:
python3 scripts/verify_all_certs.py
```

### 2. `hadamard-wreath-t271/`

```bash
cd hadamard-wreath-t271

# Full C99 witness verification (T(127), T(271)+H(1084), BH(46,6)), 19-construction Hadamard audit, and Bare Lean 4 check:
CUDA_VISIBLE_DEVICES="" make verify

# Or run Bare Lean 4.36.0 verification directly (~80s):
lean lean/wreath_paper_master.lean
```

---

## Citation & Licensing

- **Author / Maintainer:** Lin Gui (`guileen@gmail.com`)
- **Permanent Archive (Zenodo v1.0.0):** [`10.5281/zenodo.25216218`](https://doi.org/10.5281/zenodo.25216218)
- **Code & Lean Proofs:** MIT License
- **Manuscripts & Certificate Data:** CC BY 4.0
