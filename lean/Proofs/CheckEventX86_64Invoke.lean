import Requirements.CheckEventX86_64Execution
import Proofs.CheckEventX86_64Child
import Proofs.CheckAddrX86_64Equal

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

variable {x : Cpu}

theorem invoke (e : Boundary r c s) (h : Sent c s x t)
    (safe : 56 ≤ c.a.q.extent.toNat) (seen : Seen c.a.q .address) :
    ∃ u, CallRun r c t u ∧ Ready c s x u (CheckAddr.status (c.a.q.event 24) (c.a.q.event 32)) := by
  have entry := childEntry e h safe
  have result := childStatus e h safe seen

  obtain ⟨u,steps,run,val,pc,sp,active,mem,regs,amb,_⟩ := CheckAddr.X86_64.executes _ _ entry
  have reads := childRead safe
  refine ⟨u,⟨entry,?_,run,steps,e.childCode,e.reads _ (.inr (.inl reads.1)),
    e.reads _ (.inr (.inl reads.2)),e.reads _ (.inl rfl)⟩,
    pc.trans h.link,active,?_,val.trans result,?_,?_⟩
  · unfold CheckAddr.X86_64.callTrace
    rw [h.ptr,h.sp];rfl
  · rw [sp,h.sp,BitVec.sub_add_cancel]
  · rw [mem];exact h.same
  · exact Eq.trans (show saved u = saved t from
      congrArg₂ Prod.mk (regs .rbx (by simp)) (congrArg₂ Prod.mk (regs .rbp (by simp))
        (congrArg₂ Prod.mk (regs .r12 (by simp)) (congrArg₂ Prod.mk (regs .r13 (by simp))
          (congrArg₂ Prod.mk (regs .r14 (by simp)) (congrArg₂ Prod.mk (regs .r15 (by simp)) amb)))))) h.keep

theorem CallRun.unique (h : CallRun r c s t) (k : CallRun r c s u) : t = u := by
  have termination : CheckAddr.X86_64.TerminationClaim := CheckAddr.X86_64.equal.termination

  obtain ⟨w,_,_,_,unique,_⟩ := termination _ _ h.entry
  exact (unique t h.steps).trans (unique u k.steps).symm

end Libp2p.CheckEvent.X86_64
