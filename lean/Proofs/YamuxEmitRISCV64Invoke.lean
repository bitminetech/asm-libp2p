import Proofs.YamuxEmitRISCV64Deterministic
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def Back (p : Mapping) (v : Invocation) (s t : Machine) :=
  ChunkTake.RISCV64.Stable p s t ∧ t.regs.get? .PC = some v.back ∧
  t.regs.get? .x2 = some v.stack ∧ t.regs.get? .x10 = some 0#64

def ResultMemory (p : Mapping) (v : Invocation) (s t : Machine) :=
  match v.job with
  | .header _ => YamuxHeader.RISCV64.OutputBytes p s t (headerArgs v) ∧
    YamuxHeader.RISCV64.Frame p (headerArgs v).output s t
  | .consume r part => t.mem = (ChunkTake.RISCV64.result (chunk_takeCall v r part) p s).mem

theorem invoke {p : Mapping} {v : Invocation} {s : Machine}
    (args : Args v s) (entry : Loaded p v s) :
    ∃ t, Child p v s t ∧ Back p v s t ∧ ResultMemory p v s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨t,run,frame,status,bytes⟩ := YamuxHeader.RISCV64.equal.disclosure _ _ _ _ _ entry
    have k := frame.stable.1
    refine ⟨t,⟨args,entry,run⟩,⟨⟨?_,k.tags,k.effects,k.cycles,k.choices,frame.stable.2⟩,
      run.2.2,(k.registers .x2 rfl).trans args.2.2.1,status⟩,bytes,frame⟩
    intro r h
    apply k.registers
    cases r <;> first | rfl | contradiction
  | consume res val =>
    obtain ⟨t,run,stable,pc,sp,_,status,mem,_⟩ := ChunkTake.RISCV64.verified entry
    exact ⟨t,⟨args,entry,run⟩,⟨stable,pc,sp,status⟩,mem⟩

end Libp2p.YamuxEmit.RISCV64
