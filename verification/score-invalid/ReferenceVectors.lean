import Reference.ScoreInvalid

open Libp2p Libp2p.ScoreInvalid

def check (profile : BehaviourPenalty.Profile) (peer topic mode : Nat)
    (old expected : Word) : Bool :=
  let q : Request := ⟨4224,3,4,2048,3424,peer,topic,if mode == 0 then 0 else 1,
    if mode == 1 then 0 else 1,if mode == 2 then 1 else 2,old⟩
  let edits := reference profile (fun (xs : List (Word × Word)) a v => (a,v)::xs) 0 q []
  let offset := 3424 + (peer * 3 + topic) * 64 + 48
  edits == if mode < 3 then [] else [(word offset,expected)]

def main : IO Unit := do
  let mut n := 0
  for profile in [BehaviourPenalty.Profile.x86_64,.arm64,.riscv64] do
    let nan := if profile == .riscv64 then 0x7ff8000000000000 else 0x7ff8000000000042
    let values : List (Word × Word) := [
      (0,0x3ff0000000000000), (0x8000000000000000,0x3ff0000000000000),
      (1,0x3ff0000000000000), (0x3ff0000000000000,0x4000000000000000),
      (0xbff0000000000000,0), (0x4340000000000000,0x4340000000000000),
      (0x4340000000000001,0x4340000000000002), (0x7ff0000000000000,0x7ff0000000000000),
      (0x7ff0000000000042,word nan), (0x7ff8000000000042,word nan)]
    for peer in [:4] do
      for topic in [:3] do
        for mode in [:4] do
          for (old,expected) in values do
            unless check profile peer topic mode old expected do
              throw (IO.userError s!"invalid counter case {n}")
            n := n + 1
  IO.println s!"PASS {n} invalid-message reference cases"
