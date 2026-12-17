import Reference.FieldBytes
import Reference.BehaviourPenalty

namespace Libp2p.CtlExtensions
open PbNext

structure Request extends PbNext.Request where
  flags : Word
  counter : Word

def repeated (q : Request) := q.flags &&& 48 ≠ 0
instance (q : Request) : Decidable (repeated q) := by unfold repeated; infer_instance

/-- Read one protobuf field. The decoder does not consult the search selector. -/
def decoder (q : Request) : FieldBytes.Request := ⟨q.toRequest,0⟩
def readField (q : Request) := FieldBytes.readField (decoder q)

/-- Field ten, wire type zero, replaces the previous value even when false. -/
def lastPartial (q : Request) : Nat → Nat → Word → Word
  | 0, _, previous => previous
  | fuel+1, n, previous =>
    let r := readField q n
    if r.found = 1 then
      lastPartial q fuel r.next.toNat (if r.key = 80 then r.value else previous)
    else previous

def lastValue (q : Request) := lastPartial q (q.input.length+1) 0 0
def marked (q : Request) (value : Word) :=
  (if value = 0 then q.flags else q.flags ||| 64) ||| 32

def increment (f : BehaviourPenalty.Profile) (q : Request) := BehaviourPenalty.update f q.counter 1

def reference {M : Type} (f : BehaviourPenalty.Profile) (write : M → Word → Word → M)
    (io : Word) (q : Request) (m : M) :=
  if repeated q then write m (io+32) (increment f q).1
  else write m (io+16) (marked q (lastValue q))

end Libp2p.CtlExtensions
