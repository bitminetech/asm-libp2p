import Reference.StreamKill
import Reference.StreamRemoteFin

namespace Libp2p.MuxEndFrame

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

/-- The current row and liveness snapshot are taken before detaching the frame.
The release descriptor is consumed only for a live stream. -/
structure Request where
  extent : Nat
  connection : Nat
  current : Word
  live : Word
  flags : Word
  kill : StreamKill.Request

def Request.fin (q : Request) : StreamRemoteFin.Request :=
  ⟨StreamKill.flags q.kill, q.kill.kind, q.kill.failure.extent, q.kill.failure.offset,
    q.kill.failure.count, q.kill.handle⟩
def matched (q : Request) := q.live ≠ 0 ∧ q.flags &&& 8 ≠ 0
def finish (q : Request) := q.live ≠ 0 ∧ q.flags &&& 8 = 0 ∧ q.flags &&& 4 ≠ 0
instance (q : Request) : Decidable (matched q) := by unfold matched; infer_instance
instance (q : Request) : Decidable (finish q) := by unfold finish; infer_instance

def conn (p : Word) (q : Request) := p + word q.connection
def slot (p : Word) (q : Request) := p + StreamKill.slot q.kill
def detach {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  write m (conn p q+1464) (-1)

/-- RST takes precedence over FIN. Both children see an empty frame slot.
A full action list can suppress a notification but cannot undo detachment. -/
def reference {M : Type} (write : M → Word → Word → M) (terminate : M → M)
    (p actions : Word) (q : Request) (m : M) :=
  let next := detach write p q m
  if matched q then terminate next else
  if finish q then StreamRemoteFin.reference write (slot p q) actions q.fin next else next

end Libp2p.MuxEndFrame
