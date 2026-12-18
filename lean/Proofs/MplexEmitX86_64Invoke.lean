import Proofs.MplexEmitX86_64Deterministic
namespace Libp2p.MplexEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

attribute [local instance] placement

def Back (v : Invocation) (s t : Cpu) :=
  ChunkTake.X86_64.Preserved s t ∧ t.rip = v.back ∧ t.regs.rax = 0#64

def ResultMemory (v : Invocation) (s t : Cpu) :=
  match v.job with
  | .header _ => MplexHeader.X86_64.Result s t
  | .consume _ r => t.mem = ChunkTake.X86_64.result (chunk_takeBase v.base) s r

theorem invoke {r : Rights} {v : Invocation} {s : Cpu}
    (args : Args v s) (input : packed v (read s.mem) v.buffers.args)
    (entry : Loaded r v s) :
    ∃ t, Child r v s t ∧ Back v s t ∧ ResultMemory v s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨t,run,k,_⟩ := MplexHeader.X86_64.public_execution _ _ entry.1
    refine ⟨t,⟨args,input,entry,run⟩,⟨⟨?_,k.ret,k.stack,k.running⟩,k.ret.trans args.2.1,k.status⟩,k⟩
    have env := k.ambient
    simp only [VarintPut.X86_64.ambient,Prod.mk.injEq] at env
    have kept := k.preserved
    have rbx := congrArg Regs.rbx kept
    have rbp := congrArg Regs.rbp kept
    have r12 := congrArg Regs.r12 kept
    have r13 := congrArg Regs.r13 kept
    have r14 := congrArg Regs.r14 kept
    have r15 := congrArg Regs.r15 kept
    exact ⟨rbx, rbp, r12, r13, r14, r15, env⟩
  | consume res val =>
    obtain ⟨t,run,kept,status,mem,_⟩ := ChunkTake.X86_64.verified entry
    exact ⟨t,⟨args,input,entry,run⟩,⟨kept,kept.2.1.trans args.2.1,status⟩,mem⟩

end Libp2p.MplexEmit.X86_64
