import Reference.StreamKill
import Reference.QStreamOf
import Reference.QReset

namespace Libp2p.QuicStreamReset

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

/-- The dispatcher snapshots the handle and fields for each accessible
lookup stage. A missing row leaves the release descriptor unused. -/
structure Request where
  event : QReset.Input
  extent : Nat
  events : Word
  key : Word
  count : Word
  index : Word
  live : Word
  id : Word
  kill : StreamKill.Request

def matched (q : Request) : Prop :=
  q.key < q.count ∧ q.index < q.count ∧ q.live ≠ 0 ∧ q.id = q.event.stream

instance (q : Request) : Decidable (matched q) := by unfold matched; infer_instance

def used (q : Request) := q.event.header.count
def space (q : Request) := q.event.header.size - used q
def atList (p : Word) (q : Request) := p + q.events
def dest (p : Word) (q : Request) := atList p q + used q + 24

def enqueue {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let a := dest p q
  let m := write m (atList p q+16) (used q+32)
  let m := write (write m a 32) (a+8) 6
  write (write m (a+16) q.event.stream) (a+24) 0

/-- A full QUIC event list does not prevent local stream termination. -/
def notify {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  if space q < 56 then m else enqueue write p q m

def reference {M : Type} (write : M → Word → Word → M) (terminate : M → M)
    (p : Word) (q : Request) (m : M) :=
  if matched q then terminate (notify write p q m) else m

end Libp2p.QuicStreamReset
