import Models.YamuxEmitARM64Trace
import Requirements.YamuxEmitMemory
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def writer (a : Addresses) : Writer Memory where
  store := Memory.write64
  put := Memory.writeBytes
  consume := fun m d t => ChunkTake.reference (Memory.read8 m) Memory.write8 Memory.write64 id a.state a.args d t m

def Agree (P : Word → Prop) (m n : Memory) :=
  ∀ x, ¬P x → n.cells x = m.cells x

end Libp2p.YamuxEmit.ARM64
