import Proofs.QuicEmitARM64Deterministic
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def Back (v : Invocation) (s t : State) :=
  ChunkTake.ARM64.Preserved s t ∧ t.pc = v.back ∧ t.readReg64 .x0 = v.job.status

def ResultMemory (v : Invocation) (s t : State) :=
  match v.job with
  | .reset r => t.mem = QReset.ARM64.finalMemory s r
  | .reserve r => t.mem = QEvent.ARM64.referenceMemory s r
  | .handle => t.mem = StreamHandle.ARM64.finalMemory s v.q.pick ∧
    t.mem.read64 (StreamHandle.ARM64.output s) = StreamHandle.ARM64.result s v.q.pick
  | .room _ => t.mem = ShellRoom.ARM64.referenceMemory s
  | .consume _ r => t.mem = ChunkTake.ARM64.result s r

theorem invoke {v : Invocation} {s : State}
    (args : Args v s) (entry : Loaded v s) :
    ∃ t, Child v s t ∧ Back v s t ∧ ResultMemory v s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  cases job with
  | reset val =>
    obtain ⟨t,run,status,mem⟩ := QReset.ARM64.equal.reference _ _ _ entry
    obtain ⟨u,uRun,pc,_,_,kept⟩ := QReset.ARM64.equal.abi _ _ _ entry
    obtain ⟨w,wRun,_,ambient⟩ := QReset.ARM64.equal.effects _ _ _ entry
    have child : Child ⟨b,back,stack,buf,q,.reset val⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    refine ⟨t,child,⟨⟨pc,ambient,?_⟩,pc.trans args.2.1,status⟩,mem⟩
    intro j hj
    apply kept
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hj <;> decide
  | reserve val =>
    obtain ⟨t,run,status,mem⟩ := QEvent.ARM64.equal.reference _ _ _ entry
    obtain ⟨u,uRun,pc,_,_,kept⟩ := QEvent.ARM64.equal.abi _ _ _ entry
    obtain ⟨w,wRun,_,ambient⟩ := QEvent.ARM64.equal.effects _ _ _ entry
    have child : Child ⟨b,back,stack,buf,q,.reserve val⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    refine ⟨t,child,⟨⟨pc,ambient,?_⟩,pc.trans args.2.1,status⟩,mem⟩
    intro j hj
    apply kept
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hj <;> decide
  | handle =>
    obtain ⟨t,run,status,mem⟩ := StreamHandle.ARM64.equal.reference _ _ _ _ entry
    obtain ⟨u,uRun,pc,_,_,kept⟩ := StreamHandle.ARM64.equal.abi _ _ _ _ entry
    obtain ⟨w,wRun,_,ambient⟩ := StreamHandle.ARM64.equal.effects _ _ _ _ entry
    have child : Child ⟨b,back,stack,buf,q,.handle⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    refine ⟨t,child,⟨⟨pc,ambient,?_⟩,pc.trans args.2.1,status⟩,mem⟩
    intro j hj
    apply kept
    omega
  | room hd =>
    obtain ⟨t,run,status,mem,_,_⟩ := ShellRoom.ARM64.equal.reference _ _ entry.1
    obtain ⟨u,uRun,pc,_,_,kept⟩ := ShellRoom.ARM64.equal.abi _ _ entry.1
    obtain ⟨w,wRun,_,ambient⟩ := ShellRoom.ARM64.equal.effects _ _ entry.1
    have child : Child ⟨b,back,stack,buf,q,.room hd⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    have ew := childUnique child ⟨args,entry,wRun⟩
    subst u w
    refine ⟨t,child,⟨⟨pc,ambient,?_⟩,pc.trans args.2.1,status⟩,mem⟩
    intro j hj
    apply kept
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro h
    rcases h with rfl | rfl | rfl | rfl <;> revert hj <;> decide
  | consume res val =>
    obtain ⟨t,run,kept,status,mem,_⟩ := ChunkTake.ARM64.verified entry
    exact ⟨t,⟨args,entry,run⟩,⟨kept,kept.1.trans args.2.1,status⟩,mem⟩

end Libp2p.QuicEmit.ARM64
