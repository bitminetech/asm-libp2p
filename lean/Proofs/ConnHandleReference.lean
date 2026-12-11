import Reference.ConnHandle
import Proofs.HandleReference

namespace Libp2p.ConnHandle

open Libp2p.Slot (recordOffset record_range)

def leafSelection (pick : Selection extent) : Handle.Selection extent where
  table := pick.table
  index := pick.index
  valid := pick.valid
  inside := pick.inside
  indexFits := by
    have := pick.inside
    have := pick.countBound
    omega

theorem leaf_reference (pick : Selection extent) (generation : BitVec 32) :
    Handle.expected (leafSelection pick) generation = expected pick generation := by
  rw [Handle.expected_index]
  rfl

theorem leaf_offset_scale (pick : Selection extent) :
    BitVec.ofNat 64 (Handle.scale pick.table.kind) = 0x1b1fb1fb2#64 := by
  rw [pick.connection]
  rfl

theorem table_field (pick : Selection extent) : pick.table.kind.nodeField = 1296 := by
  rw [pick.connection]
  rfl

end Libp2p.ConnHandle
