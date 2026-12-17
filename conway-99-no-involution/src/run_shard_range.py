#!/usr/bin/env python3
"""Standalone self-verifying Pure Type-C shard-range runner (sm_80 / sm_89 / sm_120).

Usage:
    python3 run_shard_range.py --shard-start 63 --shard-end 48
    python3 run_shard_range.py --shard-start 0 --shard-end 15 --out-dir ./shards
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys


def detect_sm_arch() -> str:
    try:
        out = subprocess.check_output(
            ["nvidia-smi", "--query-gpu=compute_cap", "--format=csv,noheader"],
            text=True,
        ).strip().splitlines()[0].strip()
        major, minor = out.split(".")
        return f"sm_{major}{minor}"
    except Exception:
        return "sm_80"


def ensure_binary(bundle_dir: Path) -> Path:
    arch = detect_sm_arch()
    bin_path = bundle_dir / f"c99_p2_k22_v6_{arch}"
    if bin_path.exists():
        return bin_path
    nvcc = shutil.which("nvcc") or "/usr/local/cuda/bin/nvcc"
    src = bundle_dir / "c99_p2_k22_v6_warp_persistent.cu"
    cmd = [
        nvcc, "-O3", f"-arch={arch}",
        "--fmad=false", "--prec-div=true", "--prec-sqrt=true",
        "-Xcompiler", "-Wall -Wextra -pthread",
        str(src), "-o", str(bin_path),
    ]
    print(f"Compiling v6 for {arch}: {' '.join(cmd)}", flush=True)
    subprocess.run(cmd, check=True)
    return bin_path


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard-start", type=int, required=True)
    ap.add_argument("--shard-end", type=int, required=True)
    ap.add_argument("--out-dir", type=Path, default=None)
    args = ap.parse_args()

    bundle_dir = Path(sys.argv[0]).resolve().parent
    manifest = json.loads((bundle_dir / "pure_typeC_64shards_manifest.json").read_text(encoding="utf-8"))
    perm_file = bundle_dir / "pi_hard_2581.txt"
    out_dir = args.out_dir if args.out_dir is not None else (bundle_dir / "shards")
    out_dir.mkdir(parents=True, exist_ok=True)

    shards_by_id = {int(s["shard_id"]): s for s in manifest["shards"]}
    step = 1 if args.shard_end >= args.shard_start else -1
    shard_ids = list(range(args.shard_start, args.shard_end + step, step))

    bin_path = ensure_binary(bundle_dir)
    for sid in shard_ids:
        out_json = out_dir / f"shard_{sid:02d}_result.json"
        if out_json.exists():
            print(f"[SKIP] shard {sid:02d} already exists: {out_json}", flush=True)
            continue
        sh = shards_by_id[sid]
        tmp_json = out_dir / f"shard_{sid:02d}_result.json.tmp"
        cmd = [
            str(bin_path),
            "--run-typeC-shard",
            str(perm_file),
            str(sid),
            str(sh["rank_start"]),
            str(sh["rank_end"]),
            str(tmp_json),
        ]
        print(f"[RUN] shard {sid:02d} (ranks {sh['rank_start']}..{sh['rank_end']}, {sh['num_orbits']} orbits)", flush=True)
        res = subprocess.run(cmd, check=False)
        if res.returncode != 0:
            print(f"[ERROR] shard {sid:02d} rc={res.returncode}", file=sys.stderr, flush=True)
            return res.returncode
        tmp_json.replace(out_json)
        data = json.loads(out_json.read_text(encoding="utf-8"))
        print(f"[DONE] shard {sid:02d}: pairs={data['pairs_total']} nodes={data['dfs_nodes']} sols={data['solutions']} elapsed={data['elapsed_s']}s", flush=True)
        if int(data["solutions"]) > 0:
            print("!!! CANDIDATE 12-ROW SOLUTION FOUND — HALTING FOR VERIFICATION !!!", flush=True)
            return 10
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
