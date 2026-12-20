import Requirements.YamuxFrame
import Models.ShuffleGeometry

namespace Libp2p.YamuxFrame

/-- Only externally owned bytes form part of the protocol state. -/
abbrev Snapshot (a : Args) := {x : Word // a.data x} → Byte
abbrev States (a : Args) := Snapshot a → Prop
def project (a : Args) (m : Arm64.Memory) : Snapshot a := fun x => m.read8 x.val
def initial (a : Args) (s : Arm64.Memory) : States a := fun u => project a s = u

def writeState (a : Args) (before : States a) (p v : Word) : States a :=
  fun after => ∃ m : Arm64.Memory, before (project a m) ∧ project a (m.write64 p v) = after

structure ReadOnly (a : Args) (m : Arm64.Memory) : Prop where
  selected : m.read64 a.input = word (offset a.q)

structure Fields (a : Args) (frame : Word) (m : Arm64.Memory) : Prop extends ReadOnly a m where
  saved : m.read64 (frame+48) = word (offset a.q)
  size : m.read64 (frame+40) = amount a.q
  kindAt : m.read64 (frame+104) = kind a.q
  flagsAt : m.read64 (frame+112) = flags a.q

structure QueryData (a : Args) (frame : Word) (m : Arm64.Memory) : Prop extends Fields a frame m where
  connection : m.read64 (frame+64) = word (offset a.q)
  id : m.read64 (frame+72) = wire a.q
  side : m.read64 (frame+80) = YamuxFrame.side a.q

end Libp2p.YamuxFrame
