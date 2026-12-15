CC ?= gcc
CFLAGS ?= -std=c99 -O3 -Wall
LEAN ?= $(shell if [ -x /usr/local/bin/lean ]; then echo /usr/local/bin/lean; else command -v lean; fi)
PYTHON ?= python3

WITNESS_BINS := \
	build/verify_t127_witness \
	build/verify_t271_witness \
	build/verify_bh46_witness

SEARCH_BINS := \
	build/t127_monomial_mitm \
	build/t_wreath_family_sweep \
	build/t_wreath_sniper_wave2b \
	build/t331_exact_snipe \
	build/skew356_monomial_audit \
	build/bh46_6_szollosi \
	build/bh86_94_twisted_probe \
	build/bh86_u3_bh94_skew_sniper

.PHONY: verify verify-c verify-lean verify-t127-search clean

verify: verify-c verify-lean

build:
	mkdir -p build

build/verify_%: c_verifiers/verify_%.c | build
	$(CC) $(CFLAGS) $< -o $@

build/%: c_verifiers/%.c | build
	$(CC) $(CFLAGS) -pthread $< -lm -o $@

verify-c: $(WITNESS_BINS) $(SEARCH_BINS)
	@echo "==> [1/4] Verifying T(127) exact integer witness (127x127)"
	CUDA_VISIBLE_DEVICES="" ./build/verify_t127_witness certificates/t127_cert.json
	@echo "==> [2/4] Verifying T(271) & Cooper-Wallis H(1084) exact integer witnesses"
	CUDA_VISIBLE_DEVICES="" ./build/verify_t271_witness certificates/t_wreath_wave2_cert.json
	@echo "==> [3/4] Verifying BH(46,6) exact Z[zeta_6] 46x46 witness"
	CUDA_VISIBLE_DEVICES="" ./build/verify_bh46_witness
	@echo "==> [4/4] Running 22-construction Hadamard order audit & JSON certificate integrity check"
	CUDA_VISIBLE_DEVICES="" $(PYTHON) scripts/audit_new_hadamard_orders.py build/audit_check.json 271
	@$(PYTHON) -c 'import glob, json; \
		files = sorted(glob.glob("certificates/*.json")); \
		assert len(files) == 9, f"Expected 9 certificates, got {len(files)}"; \
		loaded = [(p, json.load(open(p))) for p in files]; \
		assert all("\"passed\": false" not in open(p).read() for p in files), "FAIL: \"passed\": false found in certificates"; \
		got = json.load(open("build/audit_check.json")); \
		ref = json.load(open("certificates/new_hadamard_orders_t271.json")); \
		assert got == ref, "Audit JSON mismatch vs certificates/new_hadamard_orders_t271.json"; \
		a = got["audits"][0]; \
		assert a["t271_incremental_reach_count"] == 28, a["t271_incremental_reach_count"]; \
		assert a["t271_incremental_reach_via_F_t_count"] == 13, a["t271_incremental_reach_via_F_t_count"]; \
		assert a["t271_incremental_reach_via_G_t_count"] == 15, a["t271_incremental_reach_via_G_t_count"]; \
		print("PASS: All 9 JSON certificates valid (0 failed checks); 28 incremental-reach Hadamard orders verified (13 F_271, 15 G_271).")'

verify-t127-search: build/t_wreath_family_sweep
	@echo "==> Re-running T(19) & T(127) exhaustive U_9/U_3 classification (~9s)"
	CUDA_VISIBLE_DEVICES="" ./build/t_wreath_family_sweep build/t127_repro.json --t127-only

verify-lean: | build
	@echo "==> Verifying Bare Lean 4.36.0 master proof: lean/wreath_paper_master.lean"
	@test -n "$(LEAN)" || (echo "ERROR: lean binary not found" >&2; exit 1)
	@CUDA_VISIBLE_DEVICES="" $(LEAN) lean/wreath_paper_master.lean > build/lean_verify.out 2>&1; rc=$$?; cat build/lean_verify.out; exit $$rc
	@$(PYTHON) -c 'import re, sys; \
		txt = open("build/lean_verify.out").read(); \
		assert "sorryAx" not in txt, "FAIL: sorryAx detected in Lean output"; \
		m = re.search(r"\x27wreath_paper_master_theorem\x27 depends on axioms:\s*\[([^\]]*)\]", txt); \
		assert m, "FAIL: axiom print line for wreath_paper_master_theorem not found"; \
		axioms = [x.strip() for x in m.group(1).split(",") if x.strip()]; \
		expected = ["propext", "Classical.choice", "Quot.sound"]; \
		assert axioms == expected, f"FAIL: unexpected axioms {axioms} != {expected}"; \
		print("PASS: Bare Lean verified wreath_paper_master_theorem with axioms", axioms, "and zero sorryAx.")'

clean:
	rm -rf build paper/*.aux paper/*.log paper/*.out paper/*.fls paper/*.fdb_latexmk paper/*.toc paper/*.synctex.gz
