import Proofs.MplexEmitARM64Deterministic
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

attribute [local instance] placement

def Back (v : Invocation) (s t : State) :=
  ChunkTake.ARM64.Preserved s t ∧ t.pc = v.back ∧ t.readReg64 .x0 = 0#64

def ResultMemory (v : Invocation) (s t : State) :=
  match v.job with
  | .header _ => MplexHeader.ARM64.Result s t
  | .consume _ r => t.mem = ChunkTake.ARM64.result s r

theorem invoke {v : Invocation} {s : State}
    (args : Args v s) (input : packed v (Memory.read64 s.mem) v.buffers.args)
    (entry : Loaded v s) :
    ∃ t, Child v s t ∧ Back v s t ∧ ResultMemory v s t := by
  obtain ⟨b,back,stack,buf,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨t,run,k,_⟩ := MplexHeader.ARM64.public_execution _ _ entry
    refine ⟨t,⟨args,input,entry,run⟩,⟨⟨k.ret,?_,?_⟩,k.ret.trans args.2.1,k.status⟩,k⟩
    · have sp := k.stack
      have ambient := congrArg (fun u : State => {u with sp := s.sp}) k.ambient
      change { VarintLength.ARM64.ambient t with sp := s.sp } = VarintLength.ARM64.ambient s at ambient
      rw [← sp] at ambient
      exact ambient
    · intro j hj
      by_cases fp : j = 29
      · rw [fp]; exact k.framePointer
      by_cases lr : j = 30
      · rw [lr]; exact k.link
      apply k.preserved
      simp [MplexHeader.ARM64.ProtectedReg,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x29,Reg.lr]
      all_goals bv_omega
  | consume res val =>
    obtain ⟨t,run,kept,status,mem,_⟩ := ChunkTake.ARM64.verified entry
    exact ⟨t,⟨args,input,entry,run⟩,⟨kept,kept.1.trans args.2.1,status⟩,mem⟩

end Libp2p.MplexEmit.ARM64
