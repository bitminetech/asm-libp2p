import Proofs.VarintLengthARM64
import Proofs.YamuxEmitARM64Reserve
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable {P : Word → Prop} {m : Memory}

theorem privateOf {b : Word} (within : ∀ a, Contains b 8 a → P a) : Private P b := by
  intro m v x hx
  exact VarintLength.ARM64.write64_outside _ _ _ _ fun j e => hx (within _ ⟨j,e⟩)

theorem takeAgreement (s : State) (a : Addresses) (t : ChunkTake.Request)
    (state : s.readReg64 .x0 = a.state) (input : s.readReg64 .x1 = a.args)
    (h : Agree P m s.mem) (localSpill : Private P (ChunkTake.ARM64.frame s))
    (localLink : Private P (ChunkTake.ARM64.frame s+8))
    (bytes : ∀ j < (ChunkTake.count t).toNat,
      Memory.read8 m (ChunkTake.source a.state t + word j) =
      Memory.read8 s.mem (ChunkTake.source a.state t + word j)) :
    Agree P ((writer a).consume m (s.readReg64 .x2) t) (ChunkTake.ARM64.result s t) := by
  have spills : Agree P m (ChunkTake.ARM64.spills s) :=
    (h.localStore localSpill _).localStore localLink _
  unfold ChunkTake.ARM64.result
  change Agree _ _ (ChunkTake.reference _ _ _ _ (s.readReg64 .x0) (s.readReg64 .x1) _ _ _)
  rw [state,input]
  exact Agree.consume a _ _ spills bytes id fun ht => ht

end Libp2p.YamuxEmit.ARM64
