# Reproducible Verification & Build Harness for Conway's 99-Graph Z_2 Nonexistence
PYTHON ?= python3
LEAN ?= lean
NVCC ?= nvcc
ARCH ?= sm_89
NVCC_FLAGS = -O3 -arch=$(ARCH) --fmad=false --prec-div=true --prec-sqrt=true -Xcompiler "-Wall -Wextra -pthread"

.PHONY: all verify verify-lean build-cuda verify-shard paper clean

all: verify

verify:
	$(PYTHON) scripts/verify_conway99_z2_closure.py

verify-lean:
	$(PYTHON) scripts/verify_conway99_z2_closure.py --lean-bin $(LEAN) --require-lean

build-cuda:
	mkdir -p bin
	$(NVCC) $(NVCC_FLAGS) src/c99_p2_k22_v6_warp_persistent.cu -o bin/c99_p2_k22_v6_$(ARCH)

verify-shard: build-cuda
	$(PYTHON) src/run_shard_range.py --shard-start $(SHARD) --shard-end $(SHARD) --out-dir /tmp/c99_repro_shards

paper:
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error conway99_no_involution.tex && pdflatex -interaction=nonstopmode -halt-on-error conway99_no_involution.tex

clean:
	rm -rf bin paper/*.aux paper/*.log paper/*.out
