import Proofs.IdxFindX86_64Segments
import Proofs.QuicEmitX86_64Reserve
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable {P : Word → Prop} {m : Mem}

theorem privateOf {b : Word} (within : ∀ a, Region b 8 a → P a) : Private P b := by
  intro m v x hx
  exact IdxFind.X86_64.patchOutside _ _ _ _ fun e => hx (within _ e)

theorem handleAgreement (s : Cpu) (b : Word) (q : Request)
    (h : Agree P m s.mem) (out : Private P (s.regs.rdx))
    (stack : ∀ j : StreamHandle.X86_64.StackWord, j.val < 4 → Private P (StreamHandle.X86_64.slot s j)) :
    Agree P m (StreamHandle.X86_64.returnMemory b s q.pick) := by
  apply Agree.localStore (loc:=out)
  simp only [StreamHandle.X86_64.spent,StreamHandle.X86_64.spillSlot,
    List.foldl_cons,List.foldl_nil]
  apply Agree.localStore (loc:=stack 3 (by decide))
  apply Agree.localStore (loc:=stack 2 (by decide))
  apply Agree.localStore (loc:=stack 1 (by decide))
  apply Agree.localStore (loc:=stack 0 (by decide))
  exact h

theorem takeAgreement (s : Cpu) (a : Addresses) (t : ChunkTake.Request) (b : Word)
    (state : s.regs.rdi = a.state) (input : s.regs.rsi = a.args)
    (h : Agree P m s.mem) (localSpill : Private P (ChunkTake.X86_64.frame s))
    (bytes : ∀ j < (ChunkTake.count t).toNat,
      Mem.read m (ChunkTake.source a.state t + word j) =
      Mem.read s.mem (ChunkTake.source a.state t + word j)) :
    Agree P ((writer a).consume m (s.regs.rdx) t) (ChunkTake.X86_64.result b s t) := by
  unfold ChunkTake.X86_64.result
  rw [state,input]
  exact Agree.consume a _ _ h bytes _ fun ht => ht.localStore localSpill _

end Libp2p.QuicEmit.X86_64
