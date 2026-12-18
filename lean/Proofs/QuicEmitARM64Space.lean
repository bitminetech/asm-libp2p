import Models.QuicEmitARM64Space
import Proofs.QuicEmitARM64Invoke
import Proofs.QuicEmitARM64Transfer
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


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
    unfold QReset.ARM64.finalMemory
    split <;> unfold QReset.ARM64.stackWrites <;>
      repeat' first | refine Stable.word ?_ (fun _ _ => trivial) | exact Stable.refl _ _
  · rw [mem]
    unfold QEvent.ARM64.referenceMemory
    split
    · exact Stable.refl _ _
    · unfold QEvent.ARM64.applyChange
      repeat' first | refine Stable.word ?_ (fun _ _ => trivial) | exact Stable.refl _ _
  · rw [mem.1]
    unfold StreamHandle.ARM64.finalMemory
    refine Stable.word ?_ (fun _ _ => trivial)
    unfold StreamHandle.ARM64.spent
    have fold (slots : List StreamHandle.ARM64.StackWord) (m : Memory)
        (h : Stable (fun _ => True) s.mem m) :
        Stable (fun _ => True) s.mem (slots.foldl (StreamHandle.ARM64.spill s) m) := by
      induction slots generalizing m with
      | nil => exact h
      | cons a rest ih =>
        rw [List.foldl_cons]
        apply ih
        unfold StreamHandle.ARM64.spill
        exact h.word fun _ _ => trivial
    exact fold _ _ (Stable.refl _ _)
  · rw [mem]
    exact (Stable.refl _ _).word fun _ _ => trivial
  · rw [mem]
    exact ChunkTake.ARM64.thenWrite (ChunkTake.ARM64.widen (ChunkTake.ARM64.spilled s) (fun _ _ => trivial))
      (ChunkTake.ARM64.widen (ChunkTake.ARM64.finalChanges entry) (fun _ _ => trivial))

theorem childWrites {v : Invocation} {s t : State} {P : Word → Prop}
    (h : Child v s t) (space : Space P v s) :
    Agree P s.mem t.mem := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  obtain ⟨args,entry,run⟩ := h
  cases job with
  | reset val =>
    obtain ⟨y,yRun,_,out,_⟩ := QReset.ARM64.equal.memorySafety _ _ _ entry
    have h : Child ⟨b,back,stack,buf,q,.reset val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x (.inl a))) (fun a => hx (space x (.inr a)))
  | reserve val =>
    obtain ⟨y,yRun,_,out⟩ := QEvent.ARM64.equal.memorySafety _ _ _ entry
    have h : Child ⟨b,back,stack,buf,q,.reserve val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x a))
  | handle =>
    obtain ⟨y,yRun,out,_,_⟩ := StreamHandle.ARM64.equal.memorySafety _ _ _ _ entry
    have h : Child ⟨b,back,stack,buf,q,.handle⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x (.inl a))) (fun a => hx (space x (.inr a)))
  | room hd =>
    obtain ⟨y,yRun,out,_,_⟩ := ShellRoom.ARM64.equal.memorySafety _ _ entry.1
    have h : Child ⟨b,back,stack,buf,q,.room hd⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a => hx (space x a))
  | consume res val =>
    obtain ⟨y,yRun,out,_⟩ := ChunkTake.ARM64.equal.memorySafety _ _ _ entry
    have h : Child ⟨b,back,stack,buf,q,.consume res val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out.2 x (fun a => hx (space x a))

end Libp2p.QuicEmit.ARM64
