import Requirements.CheckEventARM64Execution
import Proofs.CheckEventARM64Child
import Proofs.CheckAddrARM64Equal

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

variable {x : State}

theorem invoke (e : Boundary c s) (h : Sent c s x t)
    (safe : 56 ≤ c.a.q.extent.toNat) (seen : Seen c.a.q .address) :
    ∃ u, CallRun c t u ∧ Ready c s x u (CheckAddr.status (c.a.q.event 24) (c.a.q.event 32)) := by
  have entry := childEntry e h safe
  have result := childStatus e h safe seen

  obtain ⟨u,steps,run,val,pc,sp,active,_,mem,amb,regs⟩ := CheckAddr.ARM64.executes _ _ entry
  refine ⟨u,⟨entry,?_,run,steps⟩,pc.trans h.link,active.trans h.active,sp.trans h.sp,
    val.trans result,?_,mem.trans h.mem,amb.trans h.amb,?_⟩
  · unfold CheckAddr.ARM64.callTrace
    rw [h.ptr];rfl
  · rw [mem];exact h.same
  · intro j hj hi
    refine (regs j ?_).trans (h.regs j hj hi)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl) <;> contradiction

theorem CallRun.unique (h : CallRun c s t) (k : CallRun c s u) : t = u := by
  have termination : CheckAddr.ARM64.TerminationClaim := CheckAddr.ARM64.equal.termination

  obtain ⟨w,_,_,_,unique,_⟩ := termination _ _ h.entry
  exact (unique t h.steps).trans (unique u k.steps).symm

end Libp2p.CheckEvent.ARM64
