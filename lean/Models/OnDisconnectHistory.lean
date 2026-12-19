import Requirements.OnDisconnect
import Models.ShuffleGeometry

namespace Libp2p.OnDisconnect

/-- Only externally owned bytes form part of the protocol state. -/
abbrev Snapshot (a : Args) := {x : Word // a.data x} → Byte
abbrev States (a : Args) := Snapshot a → Prop
def project (a : Args) (m : Arm64.Memory) : Snapshot a := fun x => m.read8 x.val
def initial (a : Args) (s : Arm64.Memory) : States a := fun u => project a s = u

def writeState (a : Args) (before : States a) (p v : Word) : States a :=
  fun after => ∃ m : Arm64.Memory, before (project a m) ∧ project a (m.write64 p v) = after

end Libp2p.OnDisconnect
