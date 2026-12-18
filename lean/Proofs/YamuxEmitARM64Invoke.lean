import Proofs.YamuxEmitARM64Deterministic
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def Back (v : Invocation) (s t : State) :=
  ChunkTake.ARM64.Preserved s t ∧ t.pc = v.back ∧ t.readReg64 .x0 = 0#64

def ResultMemory (v : Invocation) (s t : State) :=
  match v.job with
  | .header _ => t.mem = YamuxHeader.ARM64.referenceMemory s
  | .consume _ r => t.mem = ChunkTake.ARM64.result s r

theorem invoke {v : Invocation} {s : State}
    (args : Args v s) (entry : Loaded v s) :
    ∃ t, Child v s t ∧ Back v s t ∧ ResultMemory v s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨t,run,mem,status,ambient⟩ := YamuxHeader.ARM64.equal.disclosure _ _ entry
    obtain ⟨u,uRun,pc,_,_,_,kept⟩ := YamuxHeader.ARM64.equal.abi _ _ entry
    have child : Child ⟨b,back,stack,buf,q,.header val⟩ s t := ⟨args,entry,run⟩
    have eu := childUnique child ⟨args,entry,uRun⟩
    subst u
    refine ⟨t,child,⟨⟨pc,ambient,?_⟩,pc.trans args.2.1,status⟩,mem⟩
    intro j hj
    have eq := kept j (by intro e; subst j; revert hj; decide) (by intro e; subst j; revert hj; decide)
      (by intro e; subst j; revert hj; decide) (by intro e; subst j; revert hj; decide)
      (by intro e; subst j; revert hj; decide)
    simp only [State.readReg64,eq]
  | consume res val =>
    obtain ⟨t,run,kept,status,mem,_⟩ := ChunkTake.ARM64.verified entry
    exact ⟨t,⟨args,entry,run⟩,⟨kept,kept.1.trans args.2.1,status⟩,mem⟩

end Libp2p.YamuxEmit.ARM64
