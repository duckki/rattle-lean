all:
	time lake build

fmt-check:
	time lake exe fmt --check

fmt:
	time lake exe fmt
