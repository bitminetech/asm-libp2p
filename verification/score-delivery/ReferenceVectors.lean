import Reference.ScoreDelivery

open Libp2p Libp2p.ScoreDelivery

def check (profile : Profile) (peer topic mode bits : Nat)
    (old cap expected : Word) : Bool :=
  let first := bits % 2 == 1
  let mesh := bits ≥ 2
  let q : Request := ⟨4224,3,4,2048,3424,peer,topic,if mode == 0 then 0 else 1,
    if mode == 1 then 0 else 1,if mode == 2 then 1 else 2,if first then 1 else 0,
    if mesh then 3 else 1,old,cap,0,0x3fe0000000000000⟩
  let write := fun (xs : List (Word × Word)) a v => (a,v)::xs
  let edits := reference profile write 0 q []
  let addr := 3424 + (peer * 3 + topic) * 64
  let p2 := if first then [(word (addr+24),expected)] else []
  let p3 := if mesh then [(word (addr+32),0x3fe0000000000000)] else []
  edits == (if mode < 3 then [] else p3 ++ p2)

def sticky (f : Word) (e : Exceptions) : Word :=
  f ||| (if e.invalid then 1 else 0) ||| (if e.denormalOperand then 2 else 0) |||
    (if e.inexact then 4 else 0)

def main : IO Unit := do
  let mut n := 0
  for profile in [BehaviourPenalty.Profile.x86_64,.arm64,.riscv64] do
    let canonical : Word := 0x7ff8000000000000
    let inf : Word := 0x7ff0000000000000
    let payload : Word := if profile == .riscv64 then canonical else 0x7ff8000000000042
    let both := if profile == .x86_64 then 0x7ff8000000000061 else payload
    let values : List (Word × Word × Word × Word) := [
      (0,inf,0x3ff0000000000000,0),
      (0x8000000000000000,0x3fe0000000000000,0x3fe0000000000000,0),
      (1,inf,0x3ff0000000000000,if profile == .x86_64 then 6 else 4),
      (0,1,1,if profile == .x86_64 then 2 else 0),
      (0x3ff0000000000000,0x4000000000000000,0x4000000000000000,0),
      (0xbff0000000000000,0x8000000000000000,0x8000000000000000,0),
      (0xc000000000000000,0xc000000000000000,0xc000000000000000,0),
      (0x4340000000000000,inf,0x4340000000000000,4),
      (0x4340000000000001,inf,0x4340000000000002,4),
      (inf,inf,inf,0), (inf,0xfff0000000000000,0xfff0000000000000,0),
      (0x7ff0000000000042,inf,payload,1), (0x7ff8000000000042,inf,payload,0),
      (0,0x7ff0000000000042,payload,1), (0x7ff8000000000061,0x7ff0000000000042,both,1)]
    for (old,cap,expected,bits) in values do
      unless accrue profile sticky 8 old cap == (8 ||| bits) do
        throw (IO.userError s!"sticky flags at {n}")
      n := n + 1
      for peer in [:4] do
        for topic in [:3] do
          for mode in [:4] do
            for sel in [:4] do
              unless check profile peer topic mode sel old cap expected do
                throw (IO.userError s!"delivery case {n}")
              n := n + 1
  IO.println s!"PASS {n} delivery reference cases"
