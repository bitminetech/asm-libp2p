import Models.YamuxEmitARM64Space
import Proofs.YamuxEmitARM64Invoke
import Proofs.YamuxEmitARM64Transfer
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

open PeerEvict.ARM64 (Stable writeWordReadable)

theorem readStable {v : Invocation} {s t : State}
    (entry : Loaded v s) (mem : ResultMemory v s t) :
    Stable (fun _ => True) s.mem t.mem := by
  unfold ResultMemory at mem
  unfold Loaded at entry
  cases eq : v.job <;> rw [eq] at mem entry <;> dsimp only at mem
  · rw [mem]
    have go (bs : List (BitVec 8)) (m : Memory) (a : Word)
        (prior : Stable (fun _ => True) s.mem m) :
        Stable (fun _ => True) s.mem (m.writeBytes a bs) := by
      induction bs generalizing m a with
      | nil => exact prior
      | cons b bs ih => exact ih _ _ (ChunkTake.ARM64.byteStable prior trivial b)
    exact go _ _ _ (Stable.refl _ _)
  · rw [mem]
    exact ChunkTake.ARM64.thenWrite (ChunkTake.ARM64.widen (ChunkTake.ARM64.spilled s) (fun _ _ => trivial))
      (ChunkTake.ARM64.widen (ChunkTake.ARM64.finalChanges entry) (fun _ _ => trivial))

theorem childWrites {v : Invocation} {s t : State} {P : Word → Prop}
    (h : Child v s t) (space : Space P v s) :
    Agree P s.mem t.mem := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  obtain ⟨args,entry,run⟩ := h
  cases job with
  | header val =>
    obtain ⟨y,yRun,out,_⟩ := YamuxHeader.ARM64.equal.memorySafety _ _ entry
    have h : Child ⟨b,back,stack,buf,q,.header val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun j eq => hx (eq.symm ▸ space j.val j.isLt))
  | consume res val =>
    obtain ⟨y,yRun,out,_⟩ := ChunkTake.ARM64.equal.memorySafety _ _ _ entry
    have h : Child ⟨b,back,stack,buf,q,.consume res val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out.2 x (fun a => hx (space x a))

end Libp2p.YamuxEmit.ARM64
