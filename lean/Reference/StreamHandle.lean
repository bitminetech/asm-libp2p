import Reference.Slot
import Reference.Handle

namespace Libp2p.StreamHandle

open Libp2p.Slot (Table ValidTable recordOffset)

/-- The caller selected a complete stream record from initialized State.
    Its extent comes from the mapped allocation. -/
structure Selection (extent : Nat) where
  table : Table
  stream : table.kind = .stream
  valid : ValidTable extent table
  index : Nat
  inside : index < table.count
  countBound : table.count ≤ 1048576

def inputOffset (pick : Selection extent) : BitVec 64 :=
  BitVec.ofNat 64 (recordOffset pick.table pick.index)

/-- Pinned State, Stream and Handle requirements at ee3fd2d. -/
def expected (pick : Selection extent) (generation : BitVec 32) : BitVec 64 :=
  generation ++ BitVec.ofNat 32 pick.index

def leafSelection (pick : Selection extent) : Handle.Selection extent where
  table := pick.table
  index := pick.index
  valid := pick.valid
  inside := pick.inside
  indexFits := by
    have := pick.inside
    have := pick.countBound
    omega

end Libp2p.StreamHandle
