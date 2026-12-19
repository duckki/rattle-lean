"""Compare compact test observations. The two pretty printers use different notation."""
import re
from itertools import zip_longest

import grammar
import reference
from common import OUT, check_source, output, require


def tokens(text):
    # The probes contain no string or character literals. Preserve constructor
    # names, argument grouping, tuples, field order, list tails and all values.
    require('"' not in text, "Unexpected string in probe output")
    text = re.sub(r"\b(?:\w+\.)+(\w+)", r"\1", text)
    text = text.replace("record {", "{").replace(":=", "=").replace(";", ",")
    text = re.sub(r"\((\w+)\)", r"\1", text)
    items = re.findall(r"\w+|\[\]|[^\s]", text)
    stack = []
    for item in items:
        if item in ("(", "{", "["):
            stack.append(item)
            if item == "[":
                continue
        elif item in (")", "}", "]"):
            require(stack and stack.pop() == {")": "(", "}": "{", "]": "["}[item],
                    f"Unbalanced observation at {item}")
            if item == "]":
                yield "∷"
                item = "[]"
        elif item == "," and stack and stack[-1] == "[":
            item = "∷"
        yield item
    require(not stack, "Unterminated observation")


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
    compare("Frontend", "CheckFrontend", reference.frontend())


if __name__ == "__main__":
    main()
