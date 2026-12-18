import Proofs.MplexEmitARM64Permissions
import Models.MplexEmitARM64Space
import Proofs.MplexEmitARM64Invoke
import Proofs.MplexEmitARM64Transfer
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

open PeerEvict.ARM64 (Stable writeWordReadable)

theorem readStable {v : Invocation} {s t : State}
    (child : Child v s t) (mem : ResultMemory v s t) :
    Stable (fun _ => True) s.mem t.mem := by
  obtain ⟨_,_,entry,run⟩ := child
  unfold ResultMemory at mem
  unfold Loaded at entry
  unfold CallRun at run
  cases eq : v.job <;> rw [eq] at mem entry run <;> dsimp only at mem
  · exact headerStable run
  · rw [mem]
    exact ChunkTake.ARM64.thenWrite (ChunkTake.ARM64.widen (ChunkTake.ARM64.spilled s) (fun _ _ => trivial))
      (ChunkTake.ARM64.widen (ChunkTake.ARM64.finalChanges entry) (fun _ _ => trivial))

attribute [local instance] placement

theorem childWrites {v : Invocation} {s t : State} {P : Word → Prop}
    (h : Child v s t) (mem : ResultMemory v s t) (space : Space P v s) :
    Agree P s.mem t.mem := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  obtain ⟨args,input,entry,run⟩ := h
  cases job with
  | header val =>
    intro x hx
    exact mem.frame x (fun w => hx (space x w))
  | consume res val =>
    obtain ⟨y,yRun,out,_⟩ := ChunkTake.ARM64.equal.memorySafety _ _ _ entry
    have h : Child ⟨b,back,stack,buf,q,.consume res val⟩ s t := ⟨args,input,entry,run⟩
    have ey := childUnique h ⟨args,input,entry,yRun⟩
    subst y
    intro x hx
    exact out.2 x (fun a => hx (space x a))

end Libp2p.MplexEmit.ARM64
