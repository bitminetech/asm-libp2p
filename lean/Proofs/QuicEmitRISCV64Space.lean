import Models.QuicEmitRISCV64Space
import Proofs.QuicEmitRISCV64Invoke
import Proofs.QuicEmitRISCV64Transfer
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

theorem childWrites {p : Mapping} {v : Invocation} {s t : Machine} {P : Word → Prop}
    (h : Child p v s t) (space : Space p P v s) :
    Agree p P s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  obtain ⟨args,entry,run⟩ := h
  cases job with
  | reset val =>
    obtain ⟨y,yRun,_,_,_,out⟩ := QReset.RISCV64.equal.memorySafety _ _ _ entry
    have h : Child p ⟨b,back,stack,buf,q,.reset val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    refine out x fun k => ?_
    obtain ⟨w,hw,eq⟩ := space x k
    exact hx w hw eq
  | reserve val =>
    obtain ⟨y,yRun,_,_,_,out⟩ := QEvent.RISCV64.equal.memorySafety _ _ _ entry
    have h : Child p ⟨b,back,stack,buf,q,.reserve val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    refine out x fun k => ?_
    obtain ⟨w,hw,eq⟩ := space x k
    exact hx w hw eq
  | handle =>
    obtain ⟨y,yRun,out,_⟩ := StreamHandle.RISCV64.equal.memorySafety _ _ _ entry
    have h : Child p ⟨b,back,stack,buf,q,.handle⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact handleAgreement _ _ _ (Agree.refl p P s) out (fun a ha => space a (.inl ha)) (fun a ha => space a (.inr ha)) x hx
  | room hd =>
    obtain ⟨y,yRun,out,_⟩ := ShellRoom.RISCV64.equal.memorySafety _ _ _ _ _ _ entry.1
    have h : Child p ⟨b,back,stack,buf,q,.room hd⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    refine out x fun j hj eq => ?_
    obtain ⟨w,hw,atW⟩ := space j hj
    exact hx w hw (eq.trans atW)
  | consume res val =>
    obtain ⟨y,yRun,out,_⟩ := ChunkTake.RISCV64.equal.memorySafety _ _ _ entry
    have h : Child p ⟨b,back,stack,buf,q,.consume res val⟩ s t := ⟨args,entry,run⟩
    have ey := childUnique h ⟨args,entry,yRun⟩
    subst y
    intro x hx
    exact out x (fun a ha => hx a (space a ha))

end Libp2p.QuicEmit.RISCV64
