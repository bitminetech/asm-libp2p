import Reference.GossipPeerDown
import Reference.ActionReserve
import Reference.PeerRelease
import Reference.Copy
import Reference.Handle

namespace Libp2p.PeerDown

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Profile := GossipPeerDown.Profile

structure Request where
  departure : GossipPeerDown.Request
  peerOffset : Nat
  generation : BitVec 32
  retention : Word
  id : List (BitVec 8)
  extent : Nat
  written : Nat

def Request.action (q : Request) : ActionReserve.Request :=
  ⟨q.extent,24,q.written,8,8⟩

def Request.release (q : Request) : PeerRelease.Request := ⟨q.departure.rows.length⟩

def Request.job (q : Request) : Copy.Job := ⟨0,48,48,0,0,q.id.length⟩

def handle (q : Request) := Handle.pack q.departure.peer.toNat q.generation

def retained (q : Request) := q.departure.scoring ≠ 0 ∧ q.retention ≠ 0

instance (q : Request) : Decidable (retained q) := by unfold retained; infer_instance

def expiry (q : Request) := q.departure.now + q.retention

def nextSlot (q : Request) : Word :=
  if retained q then (2#32 ++ (q.generation + 1)) else (0#32 ++ q.generation)

/-- Publish the old handle and exactly the live ID bytes if reservation succeeds. -/
def disconnected (q : Request) : Option (Word × List (BitVec 8)) :=
  if ShellEvent.Fits q.action then some (handle q,q.id) else none

def detach {M : Type} (store : M → Word → Word → M) (peer : Word) (m : M) : M :=
  let none := BitVec.allOnes 64
  store (store (store m (peer+8) none) (peer+80) none) (peer+88) none

/-- After detaching the links, update the retained header and expiry or release
the slot and clear every cell. The release input includes the private count buffer. -/
def reference {M : Type} (store : M → Word → Word → M)
    (release : M → Word → Word → PeerRelease.Request → M)
    (peer row : Word) (q : Request) (m : M) : M :=
  if retained q then store (store m (peer+152) (expiry q)) peer (nextSlot q)
  else release m row peer q.release

end Libp2p.PeerDown
