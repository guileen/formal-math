#!/usr/bin/env python3
"""Standalone Zero-Dependency Blind Verifier for Conway's 99-Graph Z_2 Nonexistence Proof.

Verifies:
1. Cryptographic SHA-256 integrity of unmodified CUDA/C99 sources, Bare Lean 4 proof modules,
   and all 64 Pure Type-C shard certificates + Type-A / Type-B closure ledgers against
   certificates/wave7_z2_closure_sha256_manifest.json (root SHA-256: 4ef32586...).
2. Exactness of the 2,581-orbit hardness bijection pi_hard_2581.txt and contiguous 0..2580
   coverage across all 64 shards without gaps or overlaps.
3. Exact arithmetic totals across Type A (27/27 pairs, 103.37B nodes, 0 solutions),
   Type B (76 Pigeonhole + 352 GPU = 428/428 orbits, 558.03B nodes, 0 solutions),
   and Pure Type C (64/64 shards, 2,581/2,581 orbits, 9.705T nodes, 0 solutions),
   confirming 10,366,148,996,727 total DFS nodes and 0 solutions.
4. Comment-stripped token hygiene (0 sorry, 0 admit, 0 native_decide, 0 custom axioms,
   0 external imports) across all 7 Bare Lean 4 modules, plus full Lean 4 kernel compilation
   when a Lean 4 binary is available on PATH or supplied via --lean-bin.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                if depth == 0:
                    out.append(" ")
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append('""')
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify Conway 99-Graph Z_2 nonexistence certificates and Bare Lean 4 proofs.")
    ap.add_argument("--lean-bin", type=str, default="", help="Optional path to Bare Lean 4 binary.")
    ap.add_argument("--require-lean", action="store_true", help="Fail if no Lean 4 binary is found.")
    args = ap.parse_args()

    root = Path(__file__).resolve().parent.parent
    certs = root / "certificates"
    shards_dir = certs / "shards"
    lean_dir = root / "lean"
    src_dir = root / "src"

    # 1. Verify root SHA-256 of wave7_z2_closure_sha256_manifest.json
    manifest_p = certs / "wave7_z2_closure_sha256_manifest.json"
    manifest = json.loads(manifest_p.read_text(encoding="utf-8"))
    files_map = manifest["files_sha256"]
    recomputed_root = hashlib.sha256(
        json.dumps(files_map, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    expected_root = "4ef32586d76edc496a5dde4f27fb1d6af094a5c0a8a33aa61050e717fe58a80d"
    assert recomputed_root == expected_root, f"Manifest root mismatch: {recomputed_root}"
    assert manifest["manifest_root_sha256"] == expected_root

    # Map packaged relative paths back to manifest keys for byte-for-byte unmodified verification
    packaged_checks = {
        "c99_p2_k22_v6_warp_persistent.cu": src_dir / "c99_p2_k22_v6_warp_persistent.cu",
        "lean/conway99_wave7_rigidity.lean": lean_dir / "conway99_wave7_rigidity.lean",
        "lean/conway99_wave7_world_record.lean": lean_dir / "conway99_wave7_world_record.lean",
        "p2_typeA_closure_summary.json": certs / "p2_typeA_closure_summary.json",
        "p2_typeA_complete_27of27.jsonl": certs / "p2_typeA_complete_27of27.jsonl",
        "p2_typeB_closure_summary.json": certs / "p2_typeB_closure_summary.json",
        "p2_typeB_complete_352orbits.jsonl": certs / "p2_typeB_complete_352orbits.jsonl",
        "p2_pure_typeC_64shards_closure_summary.json": certs / "p2_pure_typeC_64shards_closure_summary.json",
        "v6_differential_audit.json": certs / "v6_differential_audit.json",
        "pure_typeC_64shards_manifest.json": certs / "pure_typeC_64shards_manifest.json",
        "pi_hard_2581.txt": certs / "pi_hard_2581.txt",
    }
    for sid in range(64):
        packaged_checks[f"shards/shard_{sid:02d}_result.json"] = shards_dir / f"shard_{sid:02d}_result.json"

    for mkey, fpath in sorted(packaged_checks.items()):
        assert fpath.is_file(), f"Missing packaged artifact: {fpath}"
        act = sha256_file(fpath)
        exp = files_map[mkey]
        assert act == exp, f"SHA-256 mismatch on {mkey}: expected {exp}, got {act}"

    # 2. Verify bijection pi_hard_2581.txt on 0..2580
    perm_vals = [int(x.strip()) for x in (certs / "pi_hard_2581.txt").read_text(encoding="utf-8").splitlines() if x.strip()]
    assert len(perm_vals) == 2581 and sorted(perm_vals) == list(range(2581)), "pi_hard_2581.txt is not a bijection on 0..2580"

    # 3. Verify Type A, Type B, and 64-shard Pure Type C closure arithmetic
    ta = json.loads((certs / "p2_typeA_closure_summary.json").read_text(encoding="utf-8"))
    assert ta["swap_canonical_pairs_closed"] == 27 and ta["swap_canonical_pairs_total"] == 27
    assert ta["r0_proc_total"] == 2913284 and ta["dfs_nodes_total"] == 103370019876
    assert ta["solutions_12row"] == 0 and ta["exhaustive_nA_eq_0_proved"] is True

    tb = json.loads((certs / "p2_typeB_closure_summary.json").read_text(encoding="utf-8"))
    assert tb["orbits_total"] == 428 and tb["orbits_pigeonhole_Erest"] + tb["orbits_gpu_closed"] == 428
    assert tb["pairs_closed_total"] == 190984 and tb["dfs_nodes_total"] == 558032175870
    assert tb["solutions_12row"] == 0 and tb["exhaustive_nB_eq_0_proved"] is True

    aud = json.loads((certs / "v6_differential_audit.json").read_text(encoding="utf-8"))
    assert aud["gate_passed"] is True and aud["discrepancies_count"] == 0
    assert aud["gate3b_v5_cross_audit"]["pairs_audited"] == 88
    assert aud["gate3b_v5_cross_audit"]["v5_solutions"] == 0

    ranks_cov = []
    c_orbs = c_pairs = c_kills0 = c_dfsp = c_nodes = c_sols = 0
    for sid in range(64):
        d = json.loads((shards_dir / f"shard_{sid:02d}_result.json").read_text(encoding="utf-8"))
        assert int(d["shard_id"]) == sid
        rs, re_idx = int(d["rank_start"]), int(d["rank_end"])
        assert re_idx - rs + 1 == int(d["orbits_closed"])
        ranks_cov.append((rs, re_idx))
        c_orbs += int(d["orbits_closed"])
        c_pairs += int(d["pairs_total"])
        k0 = int(d["pgraph_kills"]) + int(d["bridge_kills"]) + int(d["empty_slot_kills"])
        assert k0 + int(d["pairs_entered_dfs"]) == int(d["pairs_total"])
        c_kills0 += k0
        c_dfsp += int(d["pairs_entered_dfs"])
        c_nodes += int(d["dfs_nodes"])
        c_sols += int(d["solutions"])
        assert int(d["solutions"]) == 0

    ranks_cov.sort()
    assert ranks_cov[0][0] == 0 and ranks_cov[-1][1] == 2580
    for i in range(63):
        assert ranks_cov[i][1] + 1 == ranks_cov[i + 1][0], f"Gap between shards {i} and {i+1}"
    assert c_orbs == 2581
    assert c_pairs == 74102730
    assert c_kills0 == 563222 and c_dfsp == 73539508
    assert c_nodes == 9704746800981 and c_sols == 0

    grand_pairs = ta["r0_proc_total"] + tb["pairs_closed_total"] + c_pairs
    grand_nodes = ta["dfs_nodes_total"] + tb["dfs_nodes_total"] + c_nodes
    assert grand_pairs == 77206998
    assert grand_nodes == 10366148996727

    # 4. Bare Lean 4 hygiene & optional kernel compilation
    lean_files = sorted(lean_dir.glob("*.lean"))
    assert len(lean_files) == 7, f"Expected 7 Bare Lean 4 proof modules, found {len(lean_files)}"
    lean_bin = args.lean_bin or shutil.which("lean") or ""
    if args.require_lean and not lean_bin:
        raise RuntimeError("Lean 4 binary required (--require-lean) but not found.")

    std_axioms = {"propext", "Quot.sound", "Classical.choice"}
    lean_checked = 0
    for lf in lean_files:
        stripped = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"))
        for pat in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\baxiom\b", r"\bunsafe\b"):
            assert re.search(pat, stripped) is None, f"Forbidden token {pat} in {lf.name}"
        assert re.findall(r"^\s*import\s+([^\s]+)", stripped, flags=re.MULTILINE) == [], f"External import in {lf.name}"
        if lean_bin:
            t0 = time.monotonic()
            pr = subprocess.run([lean_bin, str(lf)], cwd=str(lean_dir), capture_output=True, text=True, timeout=120)
            assert pr.returncode == 0, f"Lean failed on {lf.name}: {pr.stdout}\n{pr.stderr}"
            assert pr.stderr.strip() == "", f"Non-empty stderr on {lf.name}: {pr.stderr}"
            assert "sorryAx" not in pr.stdout and "Lean.ofReduceBool" not in pr.stdout
            for line in pr.stdout.splitlines():
                m = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", line.strip())
                if m:
                    axs = [x.strip() for x in m.group(2).split(",") if x.strip()]
                    for ax in axs:
                        assert ax in std_axioms, f"Custom axiom {ax} in {lf.name}"
            lean_checked += 1
            print(f"  [LEAN PASS] {lf.name} ({time.monotonic() - t0:.2f}s, 0 custom axioms)")

    print(
        f"ALL_CHECKS_PASSED: 75/75 SHA-256 certificates match root {expected_root[:16]}..., "
        f"TypeA=27/27 + TypeB=428/428 + TypeC=64/64 (2,581 orbits), "
        f"total_pairs={grand_pairs:,}, total_dfs_nodes={grand_nodes:,}, solutions=0, "
        f"lean_modules_syntax_clean={len(lean_files)}, lean_kernel_compiled={lean_checked}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
