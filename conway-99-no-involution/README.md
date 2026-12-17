# Nonexistence of Order-2 Automorphisms of a Putative Conway 99-Graph `srg(99, 14, 1, 2)`

This directory archives the unmodified C99/CUDA solvers, zero-axiom Bare Lean 4 proof scripts, 4-gate differential audit receipts, 64-shard Pure Type-C closure certificates, cryptographic SHA-256 manifest, and publication manuscript proving that **no strongly regular graph with parameters `srg(99, 14, 1, 2)` admits an automorphism of order 2**.

## Main Theorem & Corollary

- **Theorem 1.1 (Unconditional Involution Nonexistence)**: No strongly regular graph $\Gamma = \mathrm{srg}(99, 14, 1, 2)$ admits an automorphism of order $2$. Consequently, $|\mathrm{Aut}(\Gamma)|$ is odd for every putative Conway 99-graph.
- **Corollary 1.2 (Automorphism Group Collapse)**: Combining Theorem 1.1 with Behbahani–Lam (2011), Crnković–Maksimović (2020), and Cesarz–Woldar (2025), any putative Conway 99-graph satisfies $\mathrm{Aut}(\Gamma) \subseteq \{\{1\}, \mathbb{Z}_3^{\mathrm{fpf}}\}$.

## Exhaustive Three-Sector Closure Summary ($n_A + n_B + n_C = 21$)

| Sector | Closure Scope | Canonical Pairs | 0-DFS Kills | Cumulative DFS Nodes | Max Depth | 12-Row Solutions |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| **Type A ($n_A = 0$)** | `27 / 27` swap-canonical pairs (`53` ordered) | `2,913,284` | `0` | `103,370,019,876` (`0.103T`) | `5 / 12` | `0` |
| **Type B ($n_B = 0$)** | `428 / 428` orbits (`76` Pigeonhole + `352` GPU) | `190,984` | `3,412` | `558,032,175,870` (`0.558T`) | `5 / 12` | `0` |
| **Pure Type C ($n_C = 0$)** | `64 / 64` shards, `2,581 / 2,581` orbits (`0..2580`) | `74,102,730` | `563,222` | `9,704,746,800,981` (`9.705T`) | `5 / 12` | `0` |
| **Total $\mathbb{Z}_2$ Space** | **100% exhaustive, zero gaps** | **`77,206,998`** | **`566,634`** | **`10,366,148,996,727` (`10.366T`)** | **`5 / 12`** | **`0`** |

## Directory Layout

- `src/`: Unmodified C99/CUDA solver sources (`c99_p2_k22_v6_warp_persistent.cu`, `c99_conway99_solver.c`, `run_shard_range.py`).
- `lean/`: Self-contained Bare Lean 4 formalization chain (`conway99_aut_rigidity.lean`, `conway99_wave2_rigidity.lean`, `conway99_wave4_rigidity.lean`, `conway99_wave5_rigidity.lean`, `conway99_wave6_rigidity.lean`, `conway99_wave7_rigidity.lean`, `conway99_wave7_world_record.lean`, plus `lean_verify.log`; 109 verified theorems, `0` Mathlib imports, `0` `sorryAx`, `0` `native_decide`, `0` custom axioms).
- `certificates/`: All `64` per-shard JSON receipts (`shards/shard_00_result.json` .. `shard_63_result.json`), Type-A (`27/27`) and Type-B (`428/428`) ledgers, `v6_differential_audit.json`, `pi_hard_2581.txt`, `pure_typeC_64shards_manifest.json`, `world_record_seal_summary.json`, and `wave7_z2_closure_sha256_manifest.json` (root SHA-256: `4ef32586d76edc496a5dde4f27fb1d6af094a5c0a8a33aa61050e717fe58a80d`).
- `scripts/verify_conway99_z2_closure.py`: Zero-dependency blind verifier checking all SHA-256 digests, bijection/partition invariants, node/solution sums, and Bare Lean 4 kernel compilation.
- `paper/`: Full manuscript `conway99_no_involution.tex` and compiled `conway99_no_involution.pdf` (12 pages).

## Quick Verification

```bash
# 1. Verify all SHA-256 certificates, 64-shard continuity, and Bare Lean 4 hygiene
make verify

# 2. Re-compile all 7 Bare Lean 4 modules from scratch (Lean 4.36.0 / 4.37.0)
make verify-lean LEAN=/path/to/lean

# 3. Compile unmodified v6 CUDA megakernel (sm_75 / sm_80 / sm_89 / sm_120) and re-run any shard
make build-cuda ARCH=sm_120
```
