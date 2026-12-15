import Reference.IdxFind
import Reference.SeenArgs
import Reference.McArgs

namespace Libp2p.SeenFind
open IdxFind

inductive Cache where
  | seen
  | message
  deriving DecidableEq

/-- The staged request describes one cache, including the FNV home.
The occupied prefix is backed by the index and entry bytes in state. -/
structure Valid (cache : Cache) (q : Request) : Prop where
  index : IdxFind.Valid q
  paired : q.slots = 2 * (q.slots / 2)
  geometry : match cache with
    | .seen => SeenArgs.Layout q.extent q.table (q.slots/2) q.index ∧ q.stride = SeenArgs.entryBytes
    | .message => McArgs.Layout q.extent q.table (q.slots/2) q.index q.stride

def first (q : Request) : Option Entry :=
  q.entries.find? (fun e => e.name == name q)

def offset (q : Request) (e : Entry) := q.table + e.index * q.stride

/-- Offset zero denotes a miss. The first occupied matching entry wins. -/
def reference (q : Request) : Word :=
  BitVec.ofNat 64 (((first q).map (offset q)).getD 0)

def Outcome (q : Request) : Prop :=
  (first q = none ∧ reference q = 0#64) ∨
    ∃ e, first q = some e ∧ e.name = name q ∧ e ∈ q.entries ∧
      reference q ≠ 0#64 ∧ (reference q).toNat = offset q e ∧
      (reference q).toNat % 8 = 0 ∧ (reference q).toNat + q.stride ≤ q.extent

end Libp2p.SeenFind
