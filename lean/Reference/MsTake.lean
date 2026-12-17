import Reference.VarintGet

namespace Libp2p.MsTake

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  capacity : Nat
  offset : Nat
  held : List UInt8
  incoming : List UInt8

inductive Outcome where
  | partialFrame
  | complete
  | invalid
  deriving DecidableEq

def Outcome.code : Outcome → Word
  | .partialFrame => 0
  | .complete => 1
  | .invalid => 2

structure Response where
  held : List UInt8
  taken : Nat
  width : Option Nat
  outcome : Outcome
  deriving DecidableEq

/-- A complete length prefix is rejected as soon as the declared message
cannot fit. Only reaching the declared end changes the saved width. -/
def take (capacity : Nat) (held : List UInt8) (taken : Nat) : List UInt8 → Response
  | [] => ⟨held,taken,none,.partialFrame⟩
  | b :: rest =>
    if held.length < capacity then
      let next := held ++ [b]
      match VarintGet.reference next with
      | .truncated => take capacity next (taken+1) rest
      | .malformed => ⟨next,taken+1,none,.invalid⟩
      | .complete length width =>
        if length = 0 ∨ capacity < length + width then ⟨next,taken+1,none,.invalid⟩
        else if next.length < length + width then take capacity next (taken+1) rest
        else ⟨next,taken+1,some width,if b = 10 then .complete else .invalid⟩
    else ⟨held,taken,none,.invalid⟩

def reference (q : Request) := take q.capacity q.held 0 q.incoming

end Libp2p.MsTake
