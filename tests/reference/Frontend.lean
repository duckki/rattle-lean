-- Local: Differential test paired with Frontend.antt.
import Tests

open Rattle DecoderTests

#eval
  show IO Unit from do
    let valid := repeatDecl (packed 1 ⟨#[0, 6, 0, 0, 65]⟩)
    let mir ← IO.ofExcept (MIR.decode (referenceCrate valid))
    let [f] := mir.functions | throw (IO.userError "expected one function")
    let [s] := mir.program.statics | throw (IO.userError "expected one static")
    -- The AnTT test runner numbers functions by position and uses page-based placement.
    let p := { Tests.Machine.Programs.testProgram [f.item] with statics := [s] }
    let call ← IO.ofExcept (MIR.invocation p 0 [] [])
    let some state := Machine.start call (Machine.initial_memory p (Machine.placement p))
    | throw (IO.userError "bad initial placement")
    let result := Machine.run p 2000 [] state
    let ending ← IO.ofExcept (mir.interpret "test::main")
    expect "reference execution" (result == some ending)
    IO.FS.withTempDir
      fun dir => do
        let path := dir / "test.rtm"
        IO.FS.writeBinFile path (referenceCrate valid)
        roundTrip path.toString
    IO.println (reprStr (some (f.id, f.item, s, result)))
