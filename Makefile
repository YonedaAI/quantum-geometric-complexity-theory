PYTHON ?= python3
LAKE ?= lake
LATEXMK ?= latexmk

.PHONY: all build claims examples block-examples check verify paper test cache inventory compare compare-verify separation screen observations
all: build claims examples paper

cache:
	cd lean && $(LAKE) exe cache get

build:
	cd lean && $(LAKE) build QGCT

claims: build
	cd lean && $(LAKE) env lean ../verification/Targets.lean
	cd lean && $(LAKE) env lean ../verification/Claims.lean

inventory: build
	cd lean && $(LAKE) env lean ../verification/FindTarget.lean

compare:
	$(PYTHON) -B verification/compare.py transfer

compare-verify:
	$(PYTHON) -B verification/compare.py transfer --expect verification/transfer-receipt.json

# An open challenge. This target only succeeds with the unconditional theorem.
separation:
	$(PYTHON) -B verification/compare.py separation

examples: build
	cd lean && $(LAKE) env lean ../verification/Examples.lean

# Compile the one additional example dependency outside the main proof library.
block-examples:
	cd lean && $(LAKE) build QGCT.Deletion.Calibration QGCT.Fourth.Horizon
	cd lean && $(LAKE) env $(PYTHON) -B ../verification/block_examples.py

screen:
	$(PYTHON) -B research/screen.py

observations: build
	$(PYTHON) -B verification/check_observations.py

test:
	$(PYTHON) -B -m unittest discover -s verification -p 'test_*.py'

check: claims examples block-examples observations test

verify: check
	$(PYTHON) -B verification/replay.py --compare verification/receipt.json

paper:
	cd paper && $(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error main.tex

.PHONY: matrix matrix-compare matrix-verify website website-test supplement supplement-verify
supplement:
	$(PYTHON) -B verification/compare.py extension

supplement-verify:
	$(PYTHON) -B verification/compare.py extension --expect verification/extension-receipt.json

matrix: build
	$(PYTHON) -B verification/matrix.py $(MATRIX_ARGS)

matrix-compare: build
	$(PYTHON) -B verification/matrix.py $(MATRIX_ARGS) --compare

matrix-verify: build
	$(PYTHON) -B verification/matrix.py $(MATRIX_ARGS) --compare --expect verification/volume-receipt.json

website:
	cd website && npm ci && npm run build

website-test: website
	cd website && npm test
