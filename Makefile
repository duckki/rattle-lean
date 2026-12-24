# Local: Build and comparison targets for this Lean port.
.PHONY: all fmt-check fmt audit test coverage reference-tests differential compiler-check verify

all:
	time lake build

-include build/verify.mk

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
	lake build Rust Rust.Tools.Import Rust.Translation.Projection.Extract Rust.Proofs Checks.Rust Checks.RustBounds
	python3 tools/check_rust_import.py

.PHONY: rust-typed-reference
rust-typed-reference: rust-exporter
	lake build Rust.Tools.Import Rust.Tools.AnTT Checks.Resources
	python3 tools/verify/typed.py --check
