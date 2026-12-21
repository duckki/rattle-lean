# Local: Verification tooling for the Lean port of Rattle.
"""Compare compact test observations. The two pretty printers use different notation."""
from itertools import zip_longest

import generated
import grammar
import reference
from common import OUT, check_source, output, require
from observations import tokens


def compare(driver, project, observed):
    directory = OUT / project
    actual = output("lake", "env", "lean", reference.DRIVERS / (driver + ".lean"))
    (directory / "lean.txt").write_text(actual)
    a, b = list(tokens(observed)), list(tokens(actual))
    require(a and b, f"Empty result for {driver}")
    for i, (left, right) in enumerate(zip_longest(a, b)):
        if left != right:
            context = slice(max(0, i - 6), i + 7)
            raise SystemExit(f"{driver} mismatch at token {i}. See {directory}\n"
                             f"AnTT: {' '.join(a[context])}\nLean: {' '.join(b[context])}")
    print(f"{driver} matched. See {directory}", flush=True)


def main():
    check_source()
    grammar.compare()
    compare("Observations", "CheckSemantics", reference.observations())
    for driver in ("Loans", "Rules"):
        compare(driver, "Check" + driver, reference.typing(driver))
    generated.compare()
    compare("Frontend", "CheckFrontend", reference.frontend())


if __name__ == "__main__":
    main()
