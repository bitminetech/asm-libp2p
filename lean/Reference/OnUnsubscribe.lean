import Reference.PruneTo
import Reference.MeshRemove
import Reference.GSAnnounce
import Reference.TopicTidy

namespace Libp2p.OnUnsubscribe

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Byte := BitVec 8
abbrev Profile := MeshRemove.Profile

structure Topic where
  used : Word
  flags : Word
  name : List Byte
  peers : Word
  mesh : Word
  fanout : Word

structure Member where
  prune : PruneTo.Request
  leave : MeshRemove.Request

structure Request where
  name : List Byte
  count : Nat
  topic : Nat → Topic
  peers : Nat
  row : Nat → Member
  now : Word
  duration : Word
  scoring : Word
  announce : GSAnnounce.Request

def hit (q : Request) (i : Nat) :=
  (q.topic i).used ≠ 0 ∧ (q.topic i).name = q.name

instance (q : Request) (i : Nat) : Decidable (hit q i) := by unfold hit; infer_instance

def lookup (q : Request) : Nat → Nat → Option Nat
  | 0, _ => none
  | left+1, i => if hit q i then some i else lookup q left (i+1)

def target (q : Request) := lookup q q.count 0
def subscribed (t : Topic) := t.flags &&& 1 ≠ 0
def cleared (t : Topic) := t.flags &&& (~~~13#64)
def joined (m : Member) := ScoreMeshLeave.joined m.leave.departure
instance (t : Topic) : Decidable (subscribed t) := by unfold subscribed; infer_instance
instance (m : Member) : Decidable (joined m) := by unfold joined; infer_instance

/-- Remove one peer after attempting the PRUNE. The send and the
    announcement use the allocator and outbound queue state in order. -/
def departures {M : Type} (send : Nat → PruneTo.Request → M → M)
    (remove : Nat → MeshRemove.Request → M → M) (q : Request) : Nat → Nat → M → M
  | 0, _, m => m
  | n+1, j, m =>
    let r := q.row j
    let next := if joined r then remove j r.leave (send j r.prune m) else m
    departures send remove q n (j+1) next

def reference {M : Type} (clear : Nat → Word → M → M)
    (send : Nat → PruneTo.Request → M → M)
    (remove : Nat → MeshRemove.Request → M → M)
    (announce : GSAnnounce.Request → M → M) (tidy : Nat → M → M) (q : Request) (m : M) :
    Word × M :=
  (0, match target q with
    | none => m
    | some i =>
      if subscribed (q.topic i) then
        let start := clear i (cleared (q.topic i)) m
        tidy i (announce q.announce (departures send remove q q.peers 0 start))
      else m)

end Libp2p.OnUnsubscribe
