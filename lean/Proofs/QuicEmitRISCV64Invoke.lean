import Proofs.QuicEmitRISCV64Deterministic
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def Back (p : Mapping) (v : Invocation) (s t : Machine) :=
  ChunkTake.RISCV64.Stable p s t ∧ t.regs.get? .PC = some v.back ∧
  t.regs.get? .x2 = some v.stack ∧ t.regs.get? .x10 = some v.job.status

def ResultMemory (p : Mapping) (v : Invocation) (s t : Machine) :=
  match v.job with
  | .reset r => t.mem = (QReset.RISCV64.result (qresetCall v r) p s).mem
  | .reserve r => t.mem = (QEvent.RISCV64.resultState (qeventCall v r) p s).mem
  | .handle => mappedBytes (p.view t) (v.buffers.args+8) 8 =
      StreamHandle.RISCV64.result (stream_handleCall v) p s ∧
    MplexHeader.RISCV64.Outside p s t [(stream_handleCall v).frame,(stream_handleCall v).out]
  | .room _ => t.mem = ShellRoom.RISCV64.referenceMemory p s (v.buffers.events v.q) v.buffers.args
  | .consume r part => t.mem = (ChunkTake.RISCV64.result (chunk_takeCall v r part) p s).mem

theorem invoke {p : Mapping} {v : Invocation} {s : Machine}
    (args : Args v s) (entry : Loaded p v s) :
    ∃ t, Child p v s t ∧ Back p v s t ∧ ResultMemory p v s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  cases job with
  | reset val =>
    obtain ⟨t,run,status,mem⟩ := QReset.RISCV64.equal.reference _ _ _ entry
    obtain ⟨u,uRun,pc,sp,_,kept⟩ := QReset.RISCV64.equal.abi _ _ _ entry
    obtain ⟨w,wRun,effects,tags,cycles,choices⟩ := QReset.RISCV64.equal.effects _ _ _ entry
    have child : Child p ⟨b,back,stack,buf,q,.reset val⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    obtain ⟨y,yRun,_,ram,_⟩ := QReset.RISCV64.equal.memorySafety _ _ _ entry
    have ey := childUnique child ⟨args,entry,yRun⟩
    subst y
    refine ⟨t,child,⟨⟨?_,tags,effects,cycles,choices,ram⟩,pc,sp,status⟩,mem⟩
    intro r h
    apply kept
    cases r <;> first | rfl | contradiction
  | reserve val =>
    obtain ⟨t,run,status,mem⟩ := QEvent.RISCV64.equal.reference _ _ _ entry
    obtain ⟨u,uRun,pc,kept⟩ := QEvent.RISCV64.equal.abi _ _ _ entry
    obtain ⟨w,wRun,tags,effects,cycles,choices⟩ := QEvent.RISCV64.equal.effects _ _ _ entry
    have child : Child p ⟨b,back,stack,buf,q,.reserve val⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    obtain ⟨y,yRun,_,ram,_⟩ := QEvent.RISCV64.equal.memorySafety _ _ _ entry
    have ey := childUnique child ⟨args,entry,yRun⟩
    subst y
    have sp := (kept .x2 rfl).trans args.2.2.1
    refine ⟨t,child,⟨⟨?_,tags,effects,cycles,choices,ram⟩,pc,sp,status⟩,mem⟩
    intro r h
    apply kept
    cases r <;> first | rfl | contradiction
  | handle =>
    obtain ⟨t,run,status,mem⟩ := StreamHandle.RISCV64.equal.reference _ _ _ entry
    obtain ⟨u,uRun,pc,_,sp,kept⟩ := StreamHandle.RISCV64.equal.abi _ _ _ entry
    obtain ⟨w,wRun,tags,effects,cycles,choices⟩ := StreamHandle.RISCV64.equal.effects _ _ _ entry
    have child : Child p ⟨b,back,stack,buf,q,.handle⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    obtain ⟨y,yRun,_,ram,_⟩ := StreamHandle.RISCV64.equal.memorySafety _ _ _ entry
    have ey := childUnique child ⟨args,entry,yRun⟩
    subst y
    refine ⟨t,child,⟨⟨?_,tags,effects,cycles,choices,ram⟩,pc,sp,status⟩,mem⟩
    intro r h
    apply kept
    cases r <;> first | rfl | contradiction
  | room hd =>
    obtain ⟨t,run,status,mem,_⟩ := ShellRoom.RISCV64.equal.reference _ _ _ _ _ _ entry.1
    obtain ⟨u,uRun,pc,kept⟩ := ShellRoom.RISCV64.equal.abi _ _ _ _ _ _ entry.1
    obtain ⟨w,wRun,tags,effects,cycles,choices⟩ := ShellRoom.RISCV64.equal.effects _ _ _ _ _ _ entry.1
    have child : Child p ⟨b,back,stack,buf,q,.room hd⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    obtain ⟨y,yRun,_,ram,_⟩ := ShellRoom.RISCV64.equal.memorySafety _ _ _ _ _ _ entry.1
    have ey := childUnique child ⟨args,entry,yRun⟩
    subst y
    have sp := (kept .x2 rfl).trans args.2.2.1
    refine ⟨t,child,⟨⟨?_,tags,effects,cycles,choices,ram⟩,pc,sp,status⟩,mem⟩
    intro r h
    apply kept
    cases r <;> first | rfl | contradiction
  | consume res val =>
    obtain ⟨t,run,stable,pc,sp,_,status,mem,_⟩ := ChunkTake.RISCV64.verified entry
    exact ⟨t,⟨args,entry,run⟩,⟨stable,pc,sp,status⟩,mem⟩

end Libp2p.QuicEmit.RISCV64
