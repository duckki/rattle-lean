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
