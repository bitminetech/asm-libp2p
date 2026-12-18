import Models.YamuxHeaderX86_64Trace
import Models.MplexEmitX86_64Trace
import Requirements.MplexEmitMemory
namespace Libp2p.MplexEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

def writer (a : Addresses) : Writer Mem where
  store := write
  put := YamuxHeader.X86_64.writeBytes
  consume := fun m d t => ChunkTake.reference (Mem.read m) Mem.write write id a.state a.args d t m

def Agree (P : Word → Prop) (m n : Mem) :=
  ∀ x, ¬P x → n.read x = m.read x

end Libp2p.MplexEmit.X86_64
