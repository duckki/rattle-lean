-- Local: Differential test paired with Rules.antt.
import Rattle.Logic.Typing.Rules

open Rattle.Typing Rattle.Typing.Rules Rattle.Ownership Rattle.Sep.Statements

def live : List Live := [(7,1),(3,2),(3,4),(1,5)]
def guards : List (List Key) := [[1,7],[1],[1,7]]

def nested : Rattle.Language.Statement :=
  .loop
    (.seq
      (.with_storage 1 .unit
        (.seq
          (.switch (.copy 0)
            (.arm [2] (.seq (.assign 2 (.operand (.copy 3))) .skip)
              (.otherwise (.seq (.assign 4 (.operand (.copy 0))) .skip))))
          .skip))
      (.seq (.read_constant 5 (.known 0) 0 0) .skip))

#eval
  show IO Unit from do
    IO.println
    <| reprStr
        (
          [
            assigns 0 nested,
            assigns 1 nested,
            assigns 2 nested,
            assigns 3 nested,
            assigns 4 nested,
            assigns 5 nested,
            may_begin 3 live guards,
            may_begin 4 live guards,
            may_begin 7 [] guards,
            may_end 0 [],
            may_end 7 guards,
            may_end 3 guards,
            may_guard 3 [7] live guards,
            may_guard 4 [7,1] live guards,
            may_guard 4 [8] live guards,
            same_guards guards [[1,7],[1,7],[1]],
            same_guards guards [[7,1],[1,7],[1]],
            same_guards guards [[1,7],[1]]
          ],
          [
            [0,1,2,4,7].map doubled,
            [0,1,2,3].map (tally [[1,1],[1,2],[2]]).of_key,
            (unlisted (listed [.number 8,.number 4,.number 3])).map number_of,
            [0,1,2].map (fun k => number_of (model_at [.number 7,.number 2] k)),
            (now_live (4,9) live).map Prod.snd,
            now_ended 3 live [11],
            (still_live 3 live).map Prod.snd,
            not_listed [2,8,5,2] 1 6,
            (now_live (8,6) live).map Prod.fst
          ]
        )
