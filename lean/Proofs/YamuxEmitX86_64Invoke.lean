import Proofs.YamuxEmitX86_64Deterministic
namespace Libp2p.YamuxEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def Back (v : Invocation) (s t : Cpu) :=
  ChunkTake.X86_64.Preserved s t ∧ t.rip = v.back ∧ t.regs.rax = 0#64

def ResultMemory (v : Invocation) (s t : Cpu) :=
  match v.job with
  | .header _ => t.mem = YamuxHeader.X86_64.referenceMemory s
  | .consume _ r => t.mem = ChunkTake.X86_64.result (chunk_takeBase v.base) s r

theorem invoke {r : Rights} {v : Invocation} {s : Cpu}
    (args : Args v s) (entry : Loaded r v s) :
    ∃ t, Child r v s t ∧ Back v s t ∧ ResultMemory v s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨t,run,status,mem,ambient⟩ := YamuxHeader.X86_64.equal.disclosure _ _ _ entry
    obtain ⟨u,uRun,kept,sp,pc,running⟩ := YamuxHeader.X86_64.equal.abi _ _ _ entry
    have child : Child r ⟨b,back,stack,buf,q,.header val⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    subst u
    simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at ambient
    obtain ⟨bx,bp,a,d,e,f,_⟩ := kept
    exact ⟨t,child,⟨⟨⟨bx,bp,a,d,e,f,ambient⟩,pc,sp,running⟩,pc.trans args.2.1,status⟩,mem⟩
  | consume res val =>
    obtain ⟨t,run,kept,status,mem,_⟩ := ChunkTake.X86_64.verified entry
    exact ⟨t,⟨args,entry,run⟩,⟨kept,kept.2.1.trans args.2.1,status⟩,mem⟩

end Libp2p.YamuxEmit.X86_64
