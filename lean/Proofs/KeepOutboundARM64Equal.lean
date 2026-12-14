import Proofs.KeepOutboundARM64Ambient
import Proofs.KeepOutboundARM64Return
import Proofs.KeepOutboundARM64Concurrency

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro c s e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨tr,t,r.run,p.result,p.data.contents,p.data.perm⟩
  · intro c s e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨tr,t,r.run,p.pc,p.sp,p.live,p.platform,p.regs,p.fp,p.link,r.run.ambientEq p.sp p.live⟩
  · intro c s e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨tr,t,r.run,r.safe,p.data.frame.outside,p.data.frame.perms⟩
  · intro c s e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    refine ⟨tr,t,r.run,p.pc,?_,?_⟩
    · exact fun ev he eq => e.returnOutside (eq ▸ r.run.sites ev he)
    · intro _ u other pc _
      exact other.unique r.run (pc.trans p.pc.symm) (pc.symm ▸ e.returnOutside)
  · intro c s e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨tr,t,r.run,p.data.contents,fun slots len safe =>
      r.run.schedule slots len (fun w hw => (safe w hw).2)⟩
  · intro c
    obtain ⟨tr,_,all⟩ := serial c
    refine ⟨tr,?_⟩
    intro s e
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨t,r.run,p.pc⟩
  · intro c s e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨tr,t,r.run,p.result,p.data.contents,p.data.frame.outside,r.run.ambientEq p.sp p.live⟩
  · refine ⟨safeWords,safeLeaf,?_⟩
    intro c s e
    obtain ⟨tr,bound,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨tr,t,r.run,p.pc,bound⟩
  · intro c s e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    have same := r.run.ambientEq p.sp p.live
    exact ⟨tr,t,r.run,(congrArg State.trace same : (VarintLength.ARM64.ambient t).trace = (VarintLength.ARM64.ambient s).trace),same⟩

end Libp2p.KeepOutbound.ARM64
