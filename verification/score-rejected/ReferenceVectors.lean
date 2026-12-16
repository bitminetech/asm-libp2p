import Reference.ScoreRejected

open Libp2p Libp2p.ScoreRejected

def check (profile : BehaviourPenalty.Profile) (peer topic mode : Nat)
    (old expected : Word) : Bool :=
  let c : Config := ⟨4224,3,4,2048,3424,topic,if mode == 0 then 0 else 1,
    if mode == 1 then 0 else 1,if mode == 2 then 1 else 2⟩
  let count := peer + 1
  let rows := (List.range count).map fun i => (⟨(peer+i)%4,old⟩ : Delivery)
  let write := fun (xs : List (Word × Word)) a v => (a,v)::xs
  let edits := reference profile c write 0 5040 id 6022 rows []
  let cells := edits.filter (fun x => x.1 < 4224)
  let updates := rows.reverse.map fun r =>
    (word (3424 + (r.peer * 3 + topic) * 64 + 48),expected)
  cells == (if mode < 3 then [] else updates) &&
    edits.length == 3 * count + (if mode < 3 then 0 else count)

def repeated (profile : BehaviourPenalty.Profile) : Bool :=
  let c : Config := ⟨4224,3,4,2048,3424,0,1,1,2⟩
  let counters : List Word := [
    0x0000000000000000,
    0x3ff0000000000000,
    0x4000000000000000,
    0x4008000000000000,
    0x4010000000000000,
    0x4014000000000000,
    0x4018000000000000,
    0x401c000000000000,
    0x4020000000000000,
    0x4022000000000000,
    0x4024000000000000,
    0x4026000000000000,
    0x4028000000000000,
    0x402a000000000000]
  let rows := (counters.take 13).map fun old => (⟨0,old⟩ : Delivery)
  let write := fun (xs : List (Word × Word)) a v => (a,v)::xs
  let edits := reference profile c write 0 5040 id 6022 rows []
  let cells := edits.filter (fun x => x.1 < 4224)
  cells == (counters.drop 1).reverse.map (fun value => (3472,value)) && edits.length == 52

def main : IO Unit := do
  let mut n := 0
  for profile in [BehaviourPenalty.Profile.x86_64,.arm64,.riscv64] do
    unless repeated profile do throw (IO.userError "repeated rejection counter")
    n := n + 1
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
  IO.println s!"PASS {n} rejection reference cases"
