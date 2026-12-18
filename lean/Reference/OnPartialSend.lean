import Reference.Peer
import Reference.TopicFind
import Reference.GSSendPartial
import Reference.PartialFlags

namespace Libp2p.OnPartialSend

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Bytes := List (BitVec 8)

structure Request where
  peers : Peer.Geometry
  header : Nat → Word
  handle : Word
  key : TopicFind.Request
  enabled : Word
  flags : Word
  matrix : Nat
  membership : Word
  group : Bytes
  metadata : Bytes
  message : Bytes
  extent : Nat
  heap : GSAlloc.Request
  publish : Bool → GSPush.Request

def index (q : Request) := Slot.Handle.index q.handle
def row (q : Request) := q.peers.start + index q * Peer.stride
def topic (q : Request) := TopicFind.reference q.key
def connected (q : Request) := Peer.lookup q.peers q.header q.handle ≠ 0
def found (q : Request) := topic q ≠ TopicFind.sentinel
def negotiated (q : Request) := q.flags &&& 64 ≠ 0
def wants (q : Request) := q.membership &&& 8 ≠ 0
def msg (q : Request) := word q.message.length
def metaLen (q : Request) := word q.metadata.length
def approved (q : Request) := q.enabled ≠ 0 ∧ connected q ∧ negotiated q
def includeMessage (q : Request) := msg q ≠ 0 ∧ found q ∧ wants q

instance (q : Request) : Decidable (connected q) := by unfold connected; infer_instance
instance (q : Request) : Decidable (found q) := by unfold found; infer_instance
instance (q : Request) : Decidable (negotiated q) := by unfold negotiated; infer_instance
instance (q : Request) : Decidable (wants q) := by unfold wants; infer_instance
instance (q : Request) : Decidable (approved q) := by unfold approved; infer_instance
instance (q : Request) : Decidable (includeMessage q) := by unfold includeMessage; infer_instance

def selection (q : Request) : Option Bool :=
  if approved q then
    if includeMessage q then some true else if metaLen q ≠ 0 then some false else none
  else none

def align (n : Nat) := (n+7)/8*8

def parts (q : Request) (full : Bool) : List GSSendPartial.Part :=
  let name := (TopicFind.name q.key).drop 8
  let group := 56 + align name.length
  let metadata := group + align q.group.length
  let message := metadata + align q.metadata.length
  [⟨.topic,56,name⟩,⟨.group,word group,q.group⟩] ++
    (if full then [⟨.message,word message,q.message⟩] else []) ++
    (if metaLen q ≠ 0 then [⟨.metadata,word metadata,q.metadata⟩] else [])

def packet (q : Request) (full : Bool) : GSSendPartial.Request :=
  ⟨parts q full,q.extent,q.heap,q.publish full⟩

def offset (full : Bool) : Word := if full then 448 else 296

def reference {α : Type} (skip : α) (send : Bool → GSSendPartial.Request → α) (q : Request) :=
  match selection q with
  | none => skip
  | some full => send full (packet q full)

end Libp2p.OnPartialSend
