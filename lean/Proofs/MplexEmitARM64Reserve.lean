import Proofs.MplexEmitARM64Agree
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable {P : Word → Prop} {m n : Memory}

def Private (P : Word → Prop) (b : Word) :=
  ∀ z v, Agree P z (Memory.write64 z b v)

theorem Agree.localStore (h : Agree P m n) {x : Word} (loc : Private P x) (v : Word) :
    Agree P m (Memory.write64 n x v) := h.chain (loc n v)


end Libp2p.MplexEmit.ARM64
