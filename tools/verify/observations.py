"""Normalize the notation used by the AnTT and Lean pretty printers."""
import re

from common import require


def tokens(text):
    """Preserve constructors, argument grouping, fields, tuples, lists and values."""
    # Only simple names occur in the system call probes. Reject anything
    # else before stripping namespaces or whitespace inside a literal.
    require('"' not in re.sub(r'"[a-zA-Z]+"', "", text), "Unexpected string in probe output")
    text = re.sub(r"\b(?:\w+\.)+(\w+)", r"\1", text)
    text = text.replace("record {", "{").replace(":=", "=").replace(";", ",")
    text = re.sub(r"\((\w+)\)", r"\1", text)
    items = re.findall(r"\w+|\[\]|[^\s]", text)
    stack = []
    for i, item in enumerate(items):
        if item in ("(", "{", "["):
            # AnTT groups a nonempty list used as an argument or list element.
            # Keep `f [a]` distinct from `[f a]` when expanding Lean's brackets.
            nested = bool(stack and stack[-1][0] == "[")
            argument = i > 0 and items[i - 1] not in ("(", ",", "=")
            grouped = item == "[" and (nested or argument)
            stack.append((item, grouped))
            if item == "[":
                if grouped:
                    yield "("
                continue
        elif item in (")", "}", "]"):
            require(stack and stack[-1][0] == {")": "(", "}": "{", "]": "["}[item],
                    f"Unbalanced observation at {item}")
            _, grouped = stack.pop()
            if item == "]":
                yield "∷"
                yield "[]"
                if grouped:
                    yield ")"
                continue
        elif item == "," and stack and stack[-1][0] == "[":
            item = "∷"
        yield item
    require(not stack, "Unterminated observation")
