import Models.MplexEmitX86_64Calls
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

def Space (P : Word → Prop) (v : Invocation) (s : Cpu) : Prop :=
  match v.job with
  | .header _ => ∀ a, (MplexHeader.X86_64.MayWrite s a) → P a
  | .consume _ r => ∀ x, ChunkTake.X86_64.owned s r x → P x

end Libp2p.MplexEmit.X86_64
