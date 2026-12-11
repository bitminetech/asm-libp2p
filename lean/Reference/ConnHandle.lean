import Reference.Slot
import Reference.Handle

namespace Libp2p.ConnHandle

open Libp2p.Slot (Table ValidTable recordOffset)

/-- The caller selected a complete connection record from initialized State.
    Its extent comes from the mapped allocation. -/
structure Selection (extent : Nat) where
  table : Table
  connection : table.kind = .connection
  valid : ValidTable extent table
  index : Nat
  inside : index < table.count
  countBound : table.count ≤ 65536

def inputOffset (pick : Selection extent) : BitVec 64 :=
  BitVec.ofNat 64 (recordOffset pick.table pick.index)

/-- Pinned State, Connection and Handle requirements at 07e90c48. -/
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

end Libp2p.ConnHandle
