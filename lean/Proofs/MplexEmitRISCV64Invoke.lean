import Proofs.MplexEmitRISCV64Deterministic
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

attribute [local instance] placement

def Back (p : Mapping) (v : Invocation) (s t : Machine) :=
  ChunkTake.RISCV64.Stable p s t ∧ t.regs.get? .PC = some v.back ∧
  t.regs.get? .x2 = some v.stack ∧ t.regs.get? .x10 = some 0#64

def ResultMemory (p : Mapping) (v : Invocation) (s t : Machine) :=
  match v.job with
  | .header _ =>
    VarintPut.RISCV64.outputBytes p s t v.first v.second ∧
    VarintPut.RISCV64.outputBytes p s t (v.first+8) (v.second+24) ∧
    MplexHeader.RISCV64.Outside p s t [MplexHeader.RISCV64.stackRegion v.stack,
      MplexHeader.RISCV64.outputRegion v.second]
  | .consume r part => t.mem = (ChunkTake.RISCV64.result (chunk_takeCall v r part) p s).mem

theorem invoke {p : Mapping} {v : Invocation} {s : Machine}
    (args : Args v s) (input : packed v (fun x => mappedBytes (p.view s) x 8) v.buffers.args)
    (entry : Loaded p v s) :
    ∃ t, Child p v s t ∧ Back p v s t ∧ ResultMemory p v s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨t,trace,run,closed,eq,_,k,pc,_,sp,status,first,second,frame⟩ :=
      MplexHeader.RISCV64.traced_execution entry
    subst trace
    refine ⟨t,⟨args,input,entry,run,closed⟩,⟨⟨?_,k.tags,k.effects,k.cycles,k.choices,k.ram⟩,
      pc,sp,status⟩,first,second,frame⟩
    intro r h
    apply k.registers
    cases r <;> first | rfl | contradiction
  | consume res val =>
    obtain ⟨t,run,stable,pc,sp,_,status,mem,_⟩ := ChunkTake.RISCV64.verified entry
    exact ⟨t,⟨args,input,entry,run⟩,⟨stable,pc,sp,status⟩,mem⟩

end Libp2p.MplexEmit.RISCV64
