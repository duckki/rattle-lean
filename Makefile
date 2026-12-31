# Local: Build and comparison targets for this Lean port.
.PHONY: all fmt-check fmt audit test coverage reference-tests differential compiler-check verify

all:
	time lake build

-include $(firstword $(wildcard .external/verify.mk build/verify.mk))

RUST_UI_CORPUS ?= .evidence/rustc-ui/borrow-calculus

fmt-check:
	time lake exe fmt --check

fmt:
	time lake exe fmt

audit: all
	python3 tools/verify/test_bodies.py
	python3 tools/verify/bodies.py
	python3 tools/verify/audit.py

test: all
	lake test

coverage:
	python3 tools/verify/coverage.py

reference-tests:
	python3 tools/verify/reference.py

differential: test
	python3 tools/verify/test_differential.py
	python3 tools/verify/differential.py

compiler-check: all
	python3 tools/verify/compiler.py

verify: audit coverage reference-tests differential

.PHONY: rust-check
rust-check: rust-import-check
	lake build Rust Rust.Tools.Import Checks.Lowering Checks.Rust Checks.RustBorrow Checks.RustPlaces Checks.RustRoutes Checks.RustComponents Checks.RustEntry Checks.RustEffects Checks.RustStorage Checks.RustControl Checks.RustTyping Checks.RustEdges Checks.RustCoverage Checks.RustUniversal Checks.RustFresh Checks.RustFlags Checks.RustExclusiveTree Checks.RustStoreLoop Checks.RustIndex Checks.RustAnTT Checks.RustStructural Checks.RustCompatibility Checks.Resources
	python3 tools/check_rust_mir.py

.PHONY: rust-typed-check
rust-typed-check: rust-check

# Only the structured capture tool needs rustc_private.
.PHONY: rust-exporter rust-import-check
rust-exporter:
	RUSTC_BOOTSTRAP=mir_export cargo +$(shell cat tests/rust/rust-toolchain) build --locked --manifest-path tools/mir-export/Cargo.toml --target-dir build/mir-export

rust-import-check: rust-exporter
	lake build Rust Rust.Tools.RattleImport Rust.Translation.Projection.Extract Rust.Proofs Checks.Rust Checks.RustBounds Checks.RefCellTrace
	python3 tools/check_rust_import.py

.PHONY: rust-judgments
rust-judgments: rust-exporter
	lake build Rust.Tools.Import Rust.Translation.Projection.LinkOpen Rust.Proofs.Coverage.Dispatch Rust.Proofs.Coverage.Loops Rust.Proofs.Coverage.Generic Rust.Proofs.Coverage.Permissions Rust.Proofs.Coverage.OriginRows Rust.Translation.Projection.ContractRoot Rust.Proofs.Coverage.Routed Rust.Proofs.Coverage.Cells
	python3 tools/check_rust_judgments.py

.PHONY: rust-judgment-scan
rust-judgment-scan:
	python3 tools/check_judgment_scan.py "$(RUST_UI_CORPUS)"

.PHONY: rust-judgment-evidence
rust-judgment-evidence: rust-exporter
	python3 tools/project_judgment_evidence.py "$(RUST_UI_CORPUS)"

.PHONY: rust-caller-scan
rust-caller-scan: rust-judgment-scan rust-judgment-evidence
	python3 tools/check_caller_judgments.py build/judgment-evidence --corpus "$(RUST_UI_CORPUS)"

.PHONY: rust-expired-loans
rust-expired-loans: rust-judgment-evidence
	lake build Rust.Tools.RattleImport Rust.Proofs.Coverage.Expired
	python3 tools/check_caller_judgments.py build/judgment-evidence --expired

.PHONY: rust-corpus-proofs
rust-corpus-proofs: $(if $(filter --callers --sample --source-rows --row-batch --row-batch=% --indexed-graph,$(REPLAY_ARGS)),rust-caller-scan,rust-judgment-scan)
	lake build Rust.Tools.RattleImport Rust.Proofs.Coverage.ScalarInputs
	python3 tools/replay_rust_corpus.py "$(RUST_UI_CORPUS)" $(REPLAY_ARGS)

.PHONY: rust-judgment-validation
rust-judgment-validation: rust-judgments rust-judgment-scan
	lake build Rust.Proofs Checks.RustCompatibility Checks.RustCoverage
	python3 tools/check_rust_judgments.py --corpus "$(RUST_UI_CORPUS)"
	python3 tools/sample_rust_judgments.py "$(RUST_UI_CORPUS)" --check
	python3 tools/compare_rust_judgments.py

.PHONY: rust-typed-reference
rust-typed-reference: rust-exporter
	lake build Rust.Tools.Import Rust.Tools.AnTT Checks.Resources
	python3 tools/verify/typed.py --check
