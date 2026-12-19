import Requirements.OnUnsubscribe
import Models.ShuffleGeometry

namespace Libp2p.OnUnsubscribe

/-- Only externally owned bytes form part of the protocol state. -/
abbrev Snapshot (a : Args) := {x : Word // a.data x} → Byte
abbrev States (a : Args) := Snapshot a → Prop
def project (a : Args) (m : Arm64.Memory) : Snapshot a := fun x => m.read8 x.val
def initial (a : Args) (s : Arm64.Memory) : States a := fun u => project a s = u
def clearFlags (a : Args) (i : Nat) (v : Word) (before : States a) : States a :=
  fun after => ∃ m : Arm64.Memory, before (project a m) ∧ project a (m.write64 (a.topic i+8) v) = after

def release (a : Args) (i : Nat) (m : Arm64.Memory) :=
  TopicTidy.releases (m.read64 (a.topic i+8)) (m.read64 (a.topic i+312))
    (m.read64 (a.topic i+288)) (m.read64 (a.topic i+296))
instance (a : Args) (i : Nat) (m : Arm64.Memory) : Decidable (release a i m) := by
  unfold release TopicTidy.releases
  infer_instance

def tidy (a : Args) (i : Nat) (before : States a) : States a :=
  fun after => ∃ m : Arm64.Memory, before (project a m) ∧
    project a (if release a i m then m.write64 (a.topic i) 0 else m) = after

def begun (a : Args) (s : Arm64.Memory) (i : Nat) :=
  clearFlags a i (cleared (a.q.topic i)) (initial a s)

structure Header (a : Args) (m : Arm64.Memory) : Prop where
  start : m.read64 (a.state+1328) = word a.peerStart
  peers : m.read64 (a.state+1336) = word a.q.peers
  count : m.read64 (a.state+1352) = word a.q.count
  matrix : m.read64 (a.state+1360) = word a.matrix
  duration : m.read64 (a.state+840) = a.q.duration
  now : m.read64 a.now = a.q.now

end Libp2p.OnUnsubscribe
