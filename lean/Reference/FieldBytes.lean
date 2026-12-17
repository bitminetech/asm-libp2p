import Reference.PbNext

namespace Libp2p.FieldBytes
open PbNext

structure Request extends PbNext.Request where
  wanted : Word

structure Slice where
  start : Word
  length : Word
  deriving DecidableEq

def noneFound : Slice := ⟨0,0⟩

/-- The key starts at the current cursor. Passing the absolute position
after it to the field reader keeps both returned offsets slice-relative. -/
def readField (q : Request) (n : Nat) : Response :=
  match VarintGet.reference (q.input.drop n) with
  | .complete key width => field (word key) (n+width) (q.input.drop (n+width))
  | _ => invalid

def seek (q : Request) : Nat → Nat → Slice
  | 0, _ => noneFound
  | fuel+1, n =>
    let r := readField q n
    if r.found = 1 then
      if r.key &&& 7 = 2 ∧ r.key >>> 3 = q.wanted then ⟨r.value,r.length⟩
      else seek q fuel r.next.toNat
    else noneFound

def reference (q : Request) := seek q (q.input.length+1) 0

end Libp2p.FieldBytes
