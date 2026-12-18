import Proofs.VarintLengthARM64
import Proofs.QuicEmitARM64Reserve
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable {P : Word → Prop} {m : Memory}

theorem privateOf {b : Word} (within : ∀ a, Contains b 8 a → P a) : Private P b := by
  intro m v x hx
  exact VarintLength.ARM64.write64_outside _ _ _ _ fun j e => hx (within _ ⟨j,e⟩)

theorem handleAgreement (s : State) (q : Request)
    (h : Agree P m s.mem) (out : Private P (StreamHandle.ARM64.output s))
    (stack : ∀ j : StreamHandle.ARM64.StackWord, j.val < 5 → Private P (StreamHandle.ARM64.slot s j)) :
    Agree P m (StreamHandle.ARM64.finalMemory s q.pick) := by
  have fold (slots : List StreamHandle.ARM64.StackWord) (n : Memory) (rel : Agree P m n) :
      Agree P m (slots.foldl (StreamHandle.ARM64.spill s) n) := by
    induction slots generalizing n with
    | nil => exact rel
    | cons j rest ih =>
      rw [List.foldl_cons]
      apply ih
      unfold StreamHandle.ARM64.spill
      exact rel.localStore (stack j j.isLt) _
  unfold StreamHandle.ARM64.finalMemory StreamHandle.ARM64.spent
  exact (fold _ s.mem h).localStore out _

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

end Libp2p.QuicEmit.ARM64
