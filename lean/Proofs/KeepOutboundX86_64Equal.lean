import Proofs.KeepOutboundX86_64Return
import Proofs.KeepOutboundX86_64Concurrency

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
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
    exact ⟨tr,t,r.run,p.pc,p.sp,p.live,p.rbx,p.rbp,p.r12,p.r13,p.r14,p.r15,r.kept.direction,r.kept.ambientEq⟩
  · intro c s e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨tr,t,r.run,r.safe,p.data.outside⟩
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
      r.run.schedule slots len (fun w hw => (safe w hw).2.1) (fun w hw => (safe w hw).2.2)⟩
  · intro c
    obtain ⟨tr,_,all⟩ := serial c
    refine ⟨tr,?_⟩
    intro s e
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨t,r.run,p.pc⟩
  · intro c s e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨tr,t,r.run,p.result,p.data.contents,p.data.outside,r.kept.ambientEq⟩
  · refine ⟨safeWords,safeLeaf,?_⟩
    intro c s e
    obtain ⟨tr,bound,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨tr,t,r.run,p.pc,bound⟩
  · intro c s e
    obtain ⟨tr,_,all⟩ := serial c
    obtain ⟨t,r,p⟩ := all s e
    exact ⟨tr,t,r.run,r.kept.oracle,r.kept.ambientEq⟩

end Libp2p.KeepOutbound.X86_64
