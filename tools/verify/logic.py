# Local: Verification tooling for the Lean port of Rattle.
"""Inventory all of logic/ and probe the Lean interface on the path from Safe to Triple.

The declaration scan is limited to selected pinned files handled by audit.py.
A matching name or record shape is not an equation or theorem comparison.
"""
from collections import Counter
import re

import provenance

from common import OUT, RATTLE, ROOT, require

LOGIC = RATTLE / "logic"
PORT = ROOT / "Rattle/Logic"

# Account explicitly for every public declaration in the selected files. An
# omitted helper may be inlined or specialized, or have no counterpart at all.
# These names do not count as checked. No wildcard for future declarations.
INTERFACES = {
    "ownership/src/Model": ("Ownership", ""),
    "ownership/src/Ends": ("Ownership", ""),
    "ownership/src/Tokens": ("Ownership", ""),
    "ownership/src/Lifetime": ("Ownership", ""),
    "types/src/Stored/Inclusion": ("Typing.Holders.Stored", ""),
    "types/src/Stored/Loans": ("Typing.Holders.Stored", ""),
    "types/src/Stored/World": ("Typing.Holders.Stored", ""),
    "typing/src/Holders/Data": ("Typing.Holders", """
        Datatype IsBuilt IsOpened IsListOf list_trimmed trimmed_list fields_cell variant_cell
        plain_variants has_plain_variants fields_form structure_of IsDeclared whole_place
        whole_fields lend_fractured"""),
    "typing/src/Holders/Arrays": ("Typing.Holders", """
        Indexing array_struct slice_cell no_shell element_pointer array_cell ArrayAt array_part
        array_form stored_value elements_length element_place slice_laws stored_slice_laws"""),
    "typing/src/Holders/Reference": ("Typing.Holders", """
        value_cell access_by reference_cell borrowing_cell reference_form
        enter_reference leave_reference release_reference"""),
    "typing/src/Holders/Pair": ("Typing.Holders", ""),
    "typing/src/Holders/Elements": ("Typing.Holders", ""),
    "typing/src/Holders/Local": ("Typing.Holders", ""),
    "typing/src/Holders/Objects": ("Typing.Holders", """
        DynReference dyn_name like_pointer Unique by_unique as_unique hidden_form IsUniqueDyn
        unique_borrows whole_referent held_object_laws stored_object_laws hidden_holder"""),
    "typing/src/Holders/Pinned": ("Typing.Holders", """
        pinned_cell as_pin_mut pinned_cells whole_pinned IsBuiltAs inside_variant
        enter_variant"""),
    "typing/src/Holders/Part": ("Typing.Holders", ""),
    "typing/src/Loans": ("Typing", ""),
    "typing/src/Holder": ("Typing", "fsome_state fstance fholding fapart"),
    "typing/src/Context": ("Typing", """
        fevaluated foperands fheld fvariables going_by_names"""),
    "typing/src/Context/Reserves": ("Typing", ""),
    "typing/src/Context/Pieces": ("Ownership", ""),
    "checker/src/Invariant": ("Checker", "IsSound"),
    "sep/src/Statements/Control": ("Sep.Statements", """
        reframed executions lifted execution_laws executing same_code past_reserve
        reserving-bind"""),
    "triples/src/Rule": ("Triples", """
        CanAfford left_after IsDefinedCall performs_from AllowsResting stays_awake dozes
        rests_in_call entering call_starts may_return"""),
    "triples/src/Fold": ("Triples", "total_fold Permits allowing IsAmong MayAbort FallsTo MayCall CanFall"),
    "triples/src/Measure": ("Triples", "IsNoDeeper above ◌⊏◌ ◌≺◌ Cost"),
    "triples/src/Triple": ("Triples", "tree_system Runs"),
}

# The same name has a different representation. Check that it elaborates,
# but do not require the AnTT record or constructor list.
ADAPTED = {
    "Ownership.EndsByLifetime": "Prop with membership, see ends_by_atoms",
    "Typing.Holders.Stored.save": "Stored predicates return Prop",
    "Typing.Holders.Stored.new_element": "Takes the element interpretation and its Algebras.add law",
    "Typing.Holders.Stored.extended": "Explicit world and token restoration step",
    "Typing.Holders.Stored.loan_close": "Receipt packages the registered formula and its interpretation",
    "Typing.Holders.Stored.loan_close_late": "Same receipt under the lifetime end condition",
    "Typing.Holders.Stored.parked_ends": "Receipt for the original payload",
    "Typing.Holders.Opening": "Lifetime and age indexed by the access",
    "Typing.Holders.Borrowing": "Interpreted cell, ownership, parked state and ticket",
    "Typing.Holding": "Bare packages the cell, form and holder proof",
    "Typing.MayShare": "Proposition with an existential key",
    "Triples.Logic": "Includes machine parameters and the target",
}


def inventory(commands):
    """Count source and test modules separately. File counts are not coverage."""
    source = sorted(p.relative_to(LOGIC) for p in LOGIC.rglob("*.antt"))
    local = sorted(p.relative_to(PORT) for p in PORT.rglob("*.lean"))
    src = Counter(p.parts[0] for p in source if "tests" not in p.parts)
    tests = Counter(p.parts[0] for p in source if "tests" in p.parts)
    lean = Counter(p.parts[0].lower() for p in local)
    areas = sorted(src.keys() | tests.keys() | lean.keys())
    counts = ["area\tAnTT source\tAnTT tests\tLean logic"]
    counts.extend(f"{a}\t{src[a]}\t{tests[a]}\t{lean[a]}" for a in areas)
    (OUT / "logic.tsv").write_text("\n".join(counts) + "\n")
    rows = ["root\tpath"] + [f"rattle/logic\t{p}" for p in source]
    rows.extend(f"Rattle/Logic\t{p}" for p in local)
    (OUT / "logic-files.tsv").write_text("\n".join(rows) + "\n")

    # Examine the actual imports and transitive axiom dependencies. This catches
    # an unimported file, a sorry, or an extra axiom even in a private helper.
    modules = ",\n    ".join("`Rattle.Logic." + ".".join(p.with_suffix("").parts) for p in local)
    commands.append("""
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected : Array Name := #[
    """ + modules + """]
  for mod in expected do
    unless env.header.moduleNames.contains mod do throwError "Rattle does not import {mod}"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Rattle.Logic).isPrefixOf mod then
      unless expected.contains mod do throwError "Unexpected module {mod}"
      for c in data.constNames do
        for ax in ← collectAxioms c do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {mod} at {c}"
""")
    return f"{len(areas)} areas, {len(source) - sum(tests.values())} source and " \
           f"{sum(tests.values())} test modules upstream, {len(local)} Lean modules"


def interfaces(commands, declarations, check_members):
    rows = ["source\tdeclaration\tLean\tcheck"]
    checked = shapes = 0
    adapted = set()
    for path, (namespace, skipped) in INTERFACES.items():
        source = (LOGIC / (path + ".antt")).read_text()
        skip = set(skipped.split())
        for name, kind, members, _ in declarations(source):
            if name in skip:
                skip.remove(name)
                rows.append(f"{path}\t{name}\t\tno standalone check")
                continue
            lean_name = "EndsByLifetime" if name == "◌⊑◌" else name
            short = f"{namespace}.{lean_name}"
            if (path, name) == ("types/src/Stored/World", "eventually"):
                short = "Ownership.Stored.eventually"
            if (path, name) == ("types/src/Stored/Loans", "new_atom"):
                short = "Typing.Holders.Stored.new_atom_loan"
            dest = "Rattle." + short
            commands.append(f"#check {dest}")
            checked += 1
            status = "name"
            if short in ADAPTED:
                adapted.add(short)
                status += " only: " + ADAPTED[short]
            elif kind != "def":
                # The AnTT transitivity constructor uses a symbolic identifier.
                if short == "Triples.Below":
                    members = ["trans" if m == "≺_trans" else m for m in members]
                check_members(commands, dest, kind, members)
                status += " and " + ("fields" if kind == "record" else "constructors")
                shapes += 1
            rows.append(f"{path}\t{name}\t{dest}\t{status}")
        require(not skip, f"Stale exclusions in {path}: {sorted(skip)}")
    require(adapted == ADAPTED.keys(), "Stale logic representation exceptions")
    (OUT / "logic-api.tsv").write_text("\n".join(rows) + "\n")
    return f"{checked}/{len(rows)-1} names in {len(INTERFACES)} selected modules, {shapes} member lists"


# Some Lean rules take interpreted premises directly. Track names separately
# from the interface/record audit above, even for modules with all names.
RULES = {
    "Accesses": "Lacking Free IsOfVariant take_whole put_whole put_empty push take_local read_local",
    "Calls": "operand_types operand_values operand_models arguments_out leave_function by_return",
    "Control": """
        Meeting VariableFits AllFit Weakens by_weakening_to owned_in invariant_of locals_at
        cut_of all_hypotheses all_owned from_owned MayLoop loop_is_allowed by_loop
        by_continue by_join by_arrive typing_operand by_flag_test by_branch""",
    "Goals": "by_prove if_may_panic by_abort IsReturning by_result",
    "Lending/Guards": """
        same_keys has_guard without_guard same_guards are_live may_guard with_guards reorder_guards""",
    "Lifetimes": "may_end has_an_atom may_begin atoms_end by_end by_begin",
    "Operators/Chars": "char_as_number number_as_char knowing_a_byte",
    "Places": "HasSomeVariant IsAtVariant from_variable left_lens right_lens part_lens "
              "referent_lens at_variable leave part_way_back in_fields "
              "this_field later_fields at_stated StaysValid always_valid",
    "Stated": "by_coerce_to by_known_flag",
    "Switches": """
        all_keys ForEachArm for_chosen_arm IsSomeVariant IsOfVariants each_case not_listed is_other
        few_variants Tag tag_of with_tag «by_cases»""",
    "Variables": """
        IsOnTop pop with_variable storage_at knowing by_unreachable by_constant by_coerce define by_assign""",
}


# A module in this set must account for every public upstream declaration.
# This is a coverage invariant. The differences in representation still apply.
ALL_PUBLIC = {"Calls", "Control", "Lifetimes", "Operators/Chars"}
REPRESENTATION = {
    "Accesses": "Interpreted cells and variable ownership. Variants use field counts.",
    "Calls": "Operand types and postconditions are interpreted assertions.",
    "Control": "Propositions, interpreted holdings and explicit ownership laws.",
    "Goals": "Direct panic and result premises for by-value calls.",
    "Lending/Guards": "List operations with permutation and tally proofs.",
    "Lifetimes": "Explicit token laws, instantiated by Proofs/Tokens.",
    "Operators/Chars": "Interpreted scalar and character ownership. Byte sort reduced to u8.",
    "Places": "Bare packages cell, form and holder. Variant shells carry the tag bound.",
    "Stated": "Subtype premise interpreted as pointwise entailment.",
    "Switches": "Field counts and a typed local tag with an explicit validity premise.",
    "Variables": "Interpreted types. Assignment requires a computation proof.",
}

RULE_DECL = re.compile(r"^(def|abbrev|theorem|structure|inductive) (\S+)", re.M)


def rules(commands, declarations, check_members):
    """Index the pinned declaration and its counterpart, including unmapped rules."""
    root = LOGIC / "typing/src/Rules"
    port = PORT / "Typing/Rules"
    files = {str(p.relative_to(port).with_suffix("")) for p in port.rglob("*.lean")}
    require(files == RULES.keys(), f"Untracked or missing Lean rules files {files ^ RULES.keys()}")
    require(ALL_PUBLIC <= files and files == REPRESENTATION.keys(), "Stale rule coverage metadata")
    rows = ["source\tdeclaration\tAnTT line\tLean\tLean file\tLean line\tkind\tcoverage\trepresentation"]
    pending = dict(RULES)
    checked = 0
    for path in sorted(root.rglob("*.antt")):
        module = str(path.relative_to(root).with_suffix(""))
        names = {n.strip("«»"): n for n in pending.pop(module, "").split()}
        src = path.read_text()
        lean = port / (module + ".lean")
        mapped = {}
        if names:
            sources, _ = provenance.headers(lean)
            require(str(path.relative_to(provenance.UPSTREAM)) in sources,
                    f"{lean}: header must cite {path}")
            text = lean.read_text()
            mapped = {m[2]: (m[1], text.count("\n", 0, m.start()) + 1)
                      for m in RULE_DECL.finditer(text)}
        for name, kind, members, _ in declarations(src):
            head = re.search(r"^ *((?:(?:pattern|abbrev|unfoldable) )*)pub "
                             r"(?:(?:data|record) )?" + re.escape(name) + r"(?= |$)", src, re.M)
            require(head, f"Cannot locate {module}.{name}")
            line = src.count("\n", 0, head.start()) + 1
            key = f"{module}\t{name}\t{line}"
            if name not in names:
                require(module not in ALL_PUBLIC, f"{module}: missing public rule {name}")
                require(name not in mapped and f"«{name}»" not in mapped,
                        f"{module}: untracked rule {name}")
                rows.append(f"{key}\t\t\t\t\tunmapped\t")
                continue
            local = names.pop(name)
            dest = "Rattle.Typing.Rules." + local
            require(local in mapped, f"{dest} is missing from {lean}")
            decl, at = mapped[local]
            if kind != "def":
                expect = "structure" if kind == "record" else "inductive"
                check_members(commands, dest, kind, members)
            else:
                # 'each_case' is an ordinary sum eliminator, not a proposition.
                expect = "def" if head[1] or (module, name) == ("Switches", "each_case") else "theorem"
            require(decl == expect or (expect == "def" and decl == "abbrev"),
                    f"{lean}:{at}: expected {expect} for {name}, found {decl}")
            commands.append(f"#check {dest}")
            scope = "all public names" if module in ALL_PUBLIC else "partial"
            rows.append(f"{key}\t{dest}\t{lean.relative_to(ROOT)}\t{at}\t{decl}\t{scope}\t"
                        f"{REPRESENTATION[module]}")
            checked += 1
        require(not names, f"Unknown rules in {module}: {sorted(names)}")
    require(not pending, f"Unknown rule modules: {sorted(pending)}")
    (OUT / "logic-rules.tsv").write_text("\n".join(rows) + "\n")
    return (f"{checked}/{len(rows)-1} declarations from {len(RULES)} modules, "
            f"{len(ALL_PUBLIC)} modules with every public name")
