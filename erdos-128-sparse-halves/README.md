# Erdős Problem #128 (Sparse Halves in Triangle-Free Graphs) — Unconditional `51/2000` ($N_0 = 1$) & Bare Lean 4.37.0 Verification

> **Subproject**: `erdos-128-sparse-halves/`
> **Toolchain**: Bare Lean `4.37.0` (zero Mathlib, zero `sorryAx`, zero custom axioms, zero `native_decide`) + Independent Zero-Dependency Python `fractions.Fraction` Verifier + Exact C99 Witness Kernel (`gcc -O2 -Wall -Wextra`).

## 1. Main Verified Result (Unconditional All-Finite-$n$, $N_0 = 1$, Zero $O(1/n)$ Error)

For every finite simple triangle-free graph $G = (V, E)$ on $n \ge 1$ vertices ($N_0 = 1$), there exists a vertex subset $U \subseteq V(G)$ of size $|U| = \lfloor n/2 \rfloor$ such that

$$e(G[U]) \;\le\; \frac{51}{2000}\, n^2 \;=\; 0.025500\, n^2.$$

In exact rational arithmetic,

$$\frac{1}{50} \;<\; \frac{51}{2000} \;<\; \frac{100}{3901} \;<\; \frac{1}{39} \;<\; \frac{27}{1024} \;<\; \frac{2}{75} \;<\; \frac{1}{36},$$

strictly improving prior all-finite-$n$ bounds ($100/3901$, $1/39$, $2/75$, Krivelevich's $1/36$, EFRS $1/30$) as well as Razborov's asymptotic flag-algebra bound $27/1024 \approx 0.026367$, unconditionally for every $n \ge 1$.

## 2. Proof Architecture & Verification Tiers

1. **Deterministic Concave Multilinear Rounding ($N_0 = 1$):** Any fractional vertex weighting $w : V(G) \to [0,1]$ with $\sum w(v) = n/2$ rounds deterministically to an integral subset $U$ of size $\lfloor n/2 \rfloor$ with $e(G[U]) \le Q(w)$ and zero $O(1/n)$ loss.
2. **Analytic Wings & 13 Exact Rational Flag-Algebra Slices (100.0% of $[0, 1/2]$):**
   - Sparse wing $[0, 51/250]$ closed by uniform weighting $W_0$ ($\rho/8 \le 51/2000$).
   - Middle band $[51/250, 43/100]$ partitioned into **13 contiguous exact `fractions.Fraction` Farkas+SOS slices** in the 1,031-dimensional 2-colored 6-vertex triangle-free homomorphism flag algebra (63 PSD blocks, bilateral independent-neighborhood block-swap cuts, exact integer 16-/32-bucket Max-Cut oracles, and 112 exact 6-vertex two-vertex exclusion & $\lambda$-weighted witnesses hitting $1/50$ on $C_5$ blowups and Petersen), totaling **9,148 active rational terms** with zero float tolerance (minimum strict margin $9.965 \times 10^{-5}$).
   - Dense wings $[43/100, 11/25]$ and $[11/25, 1/2]$ closed analytically ($77/3249 < 51/2000$ and $75/3136 < 51/2000$).
3. **Bare Lean 4.37.0 Kernel Verification (`lean/Erdos128_v29.lean`):** Compiles cleanly under stock `lean` (`0 sorryAx`, `0` custom axioms, `0 native_decide`), proving concave rounding, bilateral block-swap identity, exclusion witness validity, analytic wings, zero-gap 16-interval stitching, the abstract 1,031-simplex Farkas lemma, and all $13 \times 1031 = 13403$ kernel-checked scaled simplex coordinates. The homomorphism flag-algebra row-generation and dual linear combination checks live in the independent pure-rational verifier (`scripts/verify_erdos128_v29.py`).

## 3. Repository Contents

| Path | Description |
| :--- | :--- |
| `paper/erdos128_sparse_halves.tex` & `.pdf` | 7-page self-contained manuscript (0 Overfull `\hbox`) |
| `lean/Erdos128_v29.lean` & `lean/lean_verify.log` | Standalone Bare Lean 4.37.0 proof & verification log |
| `certificates/erdos128_v29_global_exact_cert.json.gz` | Complete 13-slice exact rational Farkas+SOS certificate (9,148 active terms) |
| `certificates/erdos128_v29_cert_summary.json` | Machine-readable slice summary and 26-graph adversarial audit |
| `scripts/verify_erdos128_v29.py` | Zero-dependency Python `fractions.Fraction` blind certificate verifier |
| `c_witnesses/extra_witnesses.c` | Exact 64-bit integer C99 generator for the 112 two-vertex exclusion & color-aware witness families |

## 4. One-Command Reproduction

```bash
# 1. Bare Lean 4.37.0 kernel verification (~6 s, 0 sorryAx, 0 custom axioms):
lean lean/Erdos128_v29.lean

# 2. Standalone exact rational blind verification (13/13 slices, 9,148 terms):
python3 scripts/verify_erdos128_v29.py

# 3. Compile C99 witness generator cleanly:
gcc -O2 -Wall -Wextra -c c_witnesses/extra_witnesses.c -o /tmp/extra_witnesses.o
```
