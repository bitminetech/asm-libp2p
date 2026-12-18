import Models.YamuxEmitX86_64Calls
namespace Libp2p.YamuxEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

def Space (P : Word → Prop) (v : Invocation) (s : Cpu) : Prop :=
  match v.job with
  | .header _ => ∀ j < 12, P (s.regs.r8+word j)
  | .consume _ r => ∀ x, ChunkTake.X86_64.owned s r x → P x

end Libp2p.YamuxEmit.X86_64
