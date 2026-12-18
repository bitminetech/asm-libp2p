import Models.QuicEmitARM64Trace
import Requirements.QuicEmitMemory
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def writer (a : Addresses) : Writer Memory where
  store := Memory.write64
  consume := fun m d t => ChunkTake.reference (Memory.read8 m) Memory.write8 Memory.write64 id a.state a.args d t m

def Agree (P : Word → Prop) (m n : Memory) :=
  ∀ x, ¬P x → n.cells x = m.cells x

end Libp2p.QuicEmit.ARM64
