import Reference.Candidates
import Reference.SendsPartial
import Reference.GSSendIds

namespace Libp2p.GSIDontWant

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Entry where
  packet : GSSendIds.Request
  membership : Word

structure Request where
  threshold : Word
  length : Word
  start : Word
  sender : Word
  first : Word
  stride : Word
  enabled : Word
  topicFlags : Word
  topic : Nat
  topics : Nat
  table : Nat
  size : Nat
  offset : Word
  id : List (BitVec 8)
  rows : List Entry

def parts (q : Request) : List GSSendIds.Part :=
  let ids : List GSSendIds.Part := [⟨.first,q.offset,q.id,q.id.length⟩]
  GSSendIds.control .fifth ids :: ids

def mask (q : Request) : Word :=
  if q.enabled ≠ 0 ∧ q.topicFlags.getLsbD 2 = true then 16 else 0
def active (q : Request) := q.threshold ≠ 0 ∧ q.threshold ≤ q.length
instance (q : Request) : Decidable (active q) := by unfold active; infer_instance

def tag (x : Entry) := x.packet.push.tag >>> 32
def caps (x : Entry) := x.packet.push.flags &&& 10
def sub (x : Entry) := x.membership &&& 3
def partialMask (q : Request) (x : Entry) :=
  (x.membership &&& (x.packet.push.flags >>> 2)) &&& mask q

def eligible (q : Request) (a : Word) (x : Entry) : Prop :=
  a ≠ q.sender ∧ tag x = 1 ∧ caps x = 10 ∧ x.packet.push.outbound ≠ -1 ∧
  sub x = 3 ∧ partialMask q x = 0
instance (q : Request) (a : Word) (x : Entry) : Decidable (eligible q a x) := by
  unfold eligible
  infer_instance

/-- Visit peers in table order, skipping the sender and suppressed deliveries. -/
def reference {M : Type} (send : Word → Nat → Word → Entry → M → M)
    (q : Request) : Word → Word → List Entry → M → M
  | _, _, [], m => m
  | a, d, x::xs, m =>
    reference send q (a+184) (d+q.stride) xs
      (if eligible q a x then send a (xs.length+1) d x m else m)

end Libp2p.GSIDontWant
