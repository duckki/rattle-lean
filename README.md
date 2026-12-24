<!-- Local: Overview of this Lean workspace. -->
# Rattle semantics in Lean

This project formalizes [Rattle](https://github.com/anthropics/rattle) in
[Lean](https://lean-lang.org/) and uses its semantics to reason about Rust.
Execution and safety are separate parts of the formalization.

## Modules

- [Rattle](Rattle.lean) defines the intermediate language, its execution semantics, and the safety judgment.
- [Rust](Rust.lean) translates Rust MIR for execution by Rattle. Its safety modules relate typing and borrow safety to Rattle safety.
- [Main](Main.lean) provides the command-line interface.

## Documentation

- [Rattle guide](docs/rattle.md) covers building, running, and using the Lean library.
- [Rattle safety](docs/rattle-safe.md) explains the judgment and its assumptions.
- [Rust layout](docs/rust-layout.md) explains where specifications, translation, correctness statements, and proofs belong.
- [Rust guide](docs/rust.md) describes the translation and borrow-safety model.
- [Verification plan](docs/plan.md) explains how the port is checked against upstream Rattle.

## License

This project is licensed under Apache License 2.0. [License](LICENSE)

The upstream Rattle materials retain their license and notices. The vendored
`lean-miri` code is under the MIT License. [Rattle license](LICENSE-Rattle) ·
[Rattle notices](NOTICE-Rattle) · [lean-miri license](vendor/lean-miri/LICENSE-MIT)
