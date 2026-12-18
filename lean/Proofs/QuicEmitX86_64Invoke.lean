import Proofs.QuicEmitX86_64Deterministic
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def Back (v : Invocation) (s t : Cpu) :=
  ChunkTake.X86_64.Preserved s t ∧ t.rip = v.back ∧ t.regs.rax = v.job.status

def ResultMemory (v : Invocation) (s t : Cpu) :=
  match v.job with
  | .reset r => t.mem = QReset.X86_64.finalMemory (qresetBase v.base) s r
  | .reserve r => t.mem = QEvent.X86_64.referenceMemory s r
  | .handle => t.mem = StreamHandle.X86_64.returnMemory (stream_handleBase v.base) s v.q.pick ∧
    t.mem.readSize .q s.regs.rdx = StreamHandle.X86_64.result s v.q.pick
  | .room _ => t.mem = ShellRoom.X86_64.referenceMemory s
  | .consume _ r => t.mem = ChunkTake.X86_64.result (chunk_takeBase v.base) s r

theorem invoke {r : Rights} {v : Invocation} {s : Cpu}
    (args : Args v s) (entry : Loaded r v s) :
    ∃ t, Child r v s t ∧ Back v s t ∧ ResultMemory v s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  cases job with
  | reset val =>
    obtain ⟨t,run,status,mem⟩ := QReset.X86_64.equal.reference _ _ _ entry
    obtain ⟨u,uRun,pc,sp,running,kept⟩ := QReset.X86_64.equal.abi _ _ _ entry
    obtain ⟨w,wRun,_,_,ambient⟩ := QReset.X86_64.equal.effects _ _ _ entry
    have child : Child r ⟨b,back,stack,buf,q,.reset val⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at ambient
    exact ⟨t,child,⟨⟨⟨kept .rbx (by simp [QReset.X86_64.Clobbered]),kept .rbp (by simp [QReset.X86_64.Clobbered]),kept .r12 (by simp [QReset.X86_64.Clobbered]),kept .r13 (by simp [QReset.X86_64.Clobbered]),kept .r14 (by simp [QReset.X86_64.Clobbered]),kept .r15 (by simp [QReset.X86_64.Clobbered]),ambient⟩,pc,sp,running⟩,pc.trans args.2.1,status⟩,mem⟩
  | reserve val =>
    obtain ⟨t,run,status,mem⟩ := QEvent.X86_64.equal.reference _ _ _ entry
    obtain ⟨u,uRun,pc,sp,running,kept⟩ := QEvent.X86_64.equal.abi _ _ _ entry
    obtain ⟨w,wRun,_,_,ambient⟩ := QEvent.X86_64.equal.effects _ _ _ entry
    have child : Child r ⟨b,back,stack,buf,q,.reserve val⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at ambient
    exact ⟨t,child,⟨⟨⟨kept .rbx (by simp),kept .rbp (by simp),kept .r12 (by simp),kept .r13 (by simp),kept .r14 (by simp),kept .r15 (by simp),ambient⟩,pc,sp,running⟩,pc.trans args.2.1,status⟩,mem⟩
  | handle =>
    obtain ⟨t,run,status,mem⟩ := StreamHandle.X86_64.equal.reference _ _ _ _ entry
    obtain ⟨u,uRun,pc,sp,running,kept⟩ := StreamHandle.X86_64.equal.abi _ _ _ _ entry
    obtain ⟨w,wRun,_,ambient⟩ := StreamHandle.X86_64.equal.effects _ _ _ _ entry
    have child : Child r ⟨b,back,stack,buf,q,.handle⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at ambient
    exact ⟨t,child,⟨⟨⟨kept .rbx (by simp [StreamHandle.X86_64.Preserved]),kept .rbp (by simp [StreamHandle.X86_64.Preserved]),kept .r12 (by simp [StreamHandle.X86_64.Preserved]),kept .r13 (by simp [StreamHandle.X86_64.Preserved]),kept .r14 (by simp [StreamHandle.X86_64.Preserved]),kept .r15 (by simp [StreamHandle.X86_64.Preserved]),ambient⟩,pc,sp,running⟩,pc.trans args.2.1,status⟩,mem⟩
  | room hd =>
    obtain ⟨t,run,status,mem,extra⟩ := ShellRoom.X86_64.equal.reference _ _ entry.1
    obtain ⟨u,uRun,pc,sp,running,kept⟩ := ShellRoom.X86_64.equal.abi _ _ entry.1
    obtain ⟨w,wRun,_,ambient⟩ := ShellRoom.X86_64.equal.effects _ _ entry.1
    have child : Child r ⟨b,back,stack,buf,q,.room hd⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at ambient
    exact ⟨t,child,⟨⟨⟨kept .rbx (by simp),kept .rbp (by simp),kept .r12 (by simp),kept .r13 (by simp),kept .r14 (by simp),kept .r15 (by simp),ambient⟩,pc,sp,running⟩,pc.trans args.2.1,status⟩,mem⟩
  | consume res val =>
    obtain ⟨t,run,kept,status,mem,_⟩ := ChunkTake.X86_64.verified entry
    exact ⟨t,⟨args,entry,run⟩,⟨kept,kept.2.1.trans args.2.1,status⟩,mem⟩

end Libp2p.QuicEmit.X86_64
