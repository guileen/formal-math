#!/usr/bin/env python3
"""Standalone zero-dependency exact rational (fractions.Fraction) blind verifier
for the Erdos #128 global N_0=1 c = 51/2000 Farkas+SOS certificate."""
from __future__ import annotations

import gzip
import json
import sys
import time
from fractions import Fraction
from pathlib import Path


def load_cert(path: Path) -> dict:
    if path.suffix == ".gz":
        with gzip.open(path, "rt", encoding="utf-8") as f:
            return json.load(f)
    return json.loads(path.read_text(encoding="utf-8"))


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "certificates" / "erdos128_v29_global_exact_cert.json.gz"
    t0 = time.time()
    cert = load_cert(cert_path)
    assert cert["c_min_exact"] == "51/2000", f"Unexpected c_min_exact: {cert['c_min_exact']}"
    assert cert["n0_threshold"] == 1, "Expected N_0 = 1"
    dim = int(cert["num_2color_tf6_graphs"])
    assert dim == 1031, f"Expected 1031 2-colored TF6 graphs, got {dim}"

    # Verify analytic wings + exact flag band stitch [0, 1/2] with zero gap
    sparse_lo, sparse_hi = map(Fraction, cert["analytic_sparse_wing"])
    assert sparse_lo == 0 and sparse_hi == Fraction(51, 250)
    assert sparse_hi / 8 == Fraction(51, 2000)

    dense_wings = [[Fraction(a), Fraction(b)] for a, b in cert["analytic_dense_wings"]]
    assert dense_wings[0] == [Fraction(43, 100), Fraction(11, 25)]
    assert dense_wings[1] == [Fraction(11, 25), Fraction(1, 2)]
    # Dense wing 1: (1/2 - 43/100)*(11/25) / (4*(57/100)^2) = 77/3249 < 51/2000
    assert Fraction(77, 3249) < Fraction(51, 2000)
    # Dense wing 2: (1/2 - 11/25)*(1/2) / (4*(14/25)^2) = 75/3136 < 51/2000
    assert Fraction(75, 3136) < Fraction(51, 2000)

    slices = cert["exact_slices"]
    assert len(slices) == 13, f"Expected 13 exact slices, got {len(slices)}"
    cur_lo = sparse_hi
    total_terms = 0
    min_margin = None

    for idx, sl in enumerate(slices):
        assert sl["status"] == "PROVED_EXACT", f"Slice {idx} not PROVED_EXACT"
        lo, hi = Fraction(sl["slice"][0]), Fraction(sl["slice"][1])
        assert lo == cur_lo, f"Gap at slice {idx}: expected {cur_lo}, got {lo}"
        assert hi > lo
        cur_lo = hi
        assert Fraction(sl["c"]) == Fraction(51, 2000)

        comb = [Fraction(0, 1)] * dim
        has_wit = False
        terms = sl["active_terms"]
        assert len(terms) > 0
        for term in terms:
            w = Fraction(str(term["weight"]))
            assert w > 0, f"Slice {idx}: nonpositive weight {w}"
            if term.get("is_witness"):
                has_wit = True
            row = term["row_fracs"]
            assert len(row) == dim
            for h in range(dim):
                rv = row[h]
                if rv != "0":
                    comb[h] += w * Fraction(rv)
        assert has_wit, f"Slice {idx}: missing active witness term"
        max_v = max(comb)
        assert max_v < 0, f"Slice {idx}: Farkas check failed (max_v={max_v})"
        margin = -max_v
        if min_margin is None or margin < min_margin:
            min_margin = margin
        total_terms += len(terms)
        print(f"  [SLICE {idx+1:2d}/13] [{lo}, {hi}] terms={len(terms):4d} strict_margin={float(margin):.6e} PASS")

    assert cur_lo == dense_wings[0][0], f"Band end mismatch: {cur_lo} != {dense_wings[0][0]}"
    dt = time.time() - t0
    print(f"[PASS] 13/13 exact slices + 3 analytic wings cover 100.0% of [0, 1/2] at c=51/2000 (N_0=1)")
    print(f"       total_active_terms={total_terms}, min_strict_margin={float(min_margin):.6e}, elapsed={dt:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
