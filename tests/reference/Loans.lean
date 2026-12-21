-- Local: Differential test paired with Loans.antt.
import Rattle.Logic.Typing.Fits

open Rattle.Typing Rattle.Ownership

def fields := on_field 1 2 (lent_with 7) (on_field 1 0 (shared_with 3) clean)
def child := on_referent (on_contents maybe_moved) fields

def guarded :=
  with_marks {marks clean with exact := ⟨false, some [9]⟩} (on_referent maybe_moved clean)

def empty := with_marks {marks clean with exact := ⟨true,none⟩} clean
def broken := with_marks {marks clean with may_be_broken := true} clean
def twice := shared_with 3 (shared_with 5 (shared_with 3 fields))

def test (L : Loans) :=
  [
    any_of false [.a_writer, .a_reader] L,
    any_of true [.a_writer, .a_move, .a_break] L,
    any_of false [.a_move] L,
    any_of true [.a_guard] L,
    is_whole_behind L,
    is_settled L,
    loans_fit L clean,
    loans_fit L twice,
    has .a_move (marks (with_exact L broken)),
    has .a_guard (marks (with_exact L broken))
  ]

def token : Token := ⟨[20], fun _ => entire⟩

#eval
  show IO Unit from do
    let cases :=
      [
        clean,
        moved_out,
        lent_to 7,
        fields,
        child,
        guarded,
        empty,
        broken,
        after_end 7 fields,
        after_end 3 twice,
        shared_with 3 clean,
        on_referent (lent_with 8) clean
      ]
    IO.println
      (reprStr
        (
          cases.map test ++ [[is_live_key 3 [(1,7),(3,2)],is_live_key 7 [(1,7)]]],
          [
            (marks (in_variant 2 (in_variant 1 fields))).writers,
            (marks_at [.right,.left,.left] twice).readers,
            (marks_at [.right,.left,.left] (after_end 3 twice)).readers,
            (marks_at [.behind,.left] (shared_with 9 child)).readers,
            (spare_of 3 [3,1] [(1,7),(2,5),(3,2)] token).lifetime
          ]
        ))
