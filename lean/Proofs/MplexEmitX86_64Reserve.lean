import Proofs.MplexEmitX86_64Agree
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable {P : Word → Prop} {m n : Mem}

def Private (P : Word → Prop) (b : Word) :=
  ∀ z v, Agree P z (write z b v)

theorem Agree.localStore (h : Agree P m n) {x : Word} (loc : Private P x) (v : Word) :
    Agree P m (write n x v) := h.chain (loc n v)


end Libp2p.MplexEmit.X86_64
