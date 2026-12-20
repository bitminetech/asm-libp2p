import Requirements.MplexFrame
import Models.ShuffleGeometry

namespace Libp2p.MplexFrame

/-- Only externally owned bytes form part of the protocol state. -/
abbrev Snapshot (a : Args) := {x : Word // a.data x} → Byte
abbrev States (a : Args) := Snapshot a → Prop
def project (a : Args) (m : Arm64.Memory) : Snapshot a := fun x => m.read8 x.val
def initial (a : Args) (s : Arm64.Memory) : States a := fun u => project a s = u

def writeState (a : Args) (before : States a) (p v : Word) : States a :=
  fun after => ∃ m : Arm64.Memory, before (project a m) ∧ project a (m.write64 p v) = after

def preparedState (a : Args) (m : Arm64.Memory) :=
  writeState a (writeState a (writeState a (initial a m)
    (a.connection+1472) a.q.length) (a.connection+1464) (-1)) (a.connection+1480) 0

structure ReadOnly (a : Args) (m : Arm64.Memory) : Prop where
  selected : m.read64 a.input = word (offset a.q)
  header : m.read64 (a.input+8) = a.q.header
  length : m.read64 (a.input+16) = a.q.length

structure QueryData (a : Args) (frame : Word) (m : Arm64.Memory) : Prop extends ReadOnly a m where
  saved : m.read64 (frame+48) = word (offset a.q)
  head : m.read64 (frame+64) = MuxFind.headIndex a.q.chain
  id : m.read64 (frame+72) = wire a.q
  side : m.read64 (frame+80) = MplexFrame.side a.q

end Libp2p.MplexFrame
