<!-- Local: Overview of this Lean workspace. -->
# Rattle semantics in Lean

This project formalizes [Rattle](https://github.com/anthropics/rattle) in
[Lean](https://lean-lang.org/).
Execution and safety are separate parts of the formalization.

## Modules

- [Rattle](Rattle.lean) defines the intermediate language, its execution semantics, and the safety judgment.
- [Main](Main.lean) provides the command-line interface.

## Documentation

- [Rattle guide](docs/rattle.md) covers building, running, and using the Lean library.
- [Rattle safety](docs/rattle-safe.md) explains the judgment and its assumptions.
- [Verification plan](docs/plan.md) explains how the port is checked against upstream Rattle.

See the [Rattle license](LICENSE-Rattle) and [notices](NOTICE-Rattle).
