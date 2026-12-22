<!-- Local: Overview of this Lean workspace. -->
# Rattle semantics in Lean

This project formalizes [Rattle](https://github.com/anthropics/rattle) in
[Lean](https://lean-lang.org/) and uses its semantics to reason about Rust.
Execution and safety are separate parts of the formalization.

## Modules

- [Rattle](Rattle.lean) defines the intermediate language, its execution semantics, and the safety judgment.
- [Rust](Rust.lean) translates Rust MIR for execution by Rattle. Its safety modules define a separate borrow-safety judgment and relate it to Rattle safety.
- [Main](Main.lean) provides the command-line interface.

## Documentation

- [Rattle guide](docs/rattle.md) covers building, running, and using the Lean library.
- [Rattle safety](docs/rattle-safe.md) explains the judgment and its assumptions.
- [Rust layout](docs/rust-layout.md) explains where specifications, translation, correctness statements, and proofs belong.
- [Rust guide](docs/rust.md) describes the translation and borrow-safety model.
- [Verification plan](docs/plan.md) explains how the port is checked against upstream Rattle.

See the [Rattle license](LICENSE-Rattle) and [notices](NOTICE-Rattle).
