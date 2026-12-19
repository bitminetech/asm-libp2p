import Requirements.CheckEventRISCV64Execution
import Proofs.CheckEventRISCV64Child
import Proofs.CheckAddrRISCV64Equal

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {x : Machine}

theorem childPC (h : CheckAddr.RISCV64.Run c.child t u) : u.regs.get? .PC = some c.resume := by
  unfold CheckAddr.RISCV64.Run at h
  generalize CheckAddr.RISCV64.trace c.child = obs at h
  induction h with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem invoke (e : Boundary c p s) (resume : p.executable c.resume) (h : Sent c p s x t)
    (safe : 56 ≤ c.a.q.extent.toNat) (seen : Seen c.a.q .address) :
    ∃ u, CallRun c p t u ∧ Ready c p s x u (CheckAddr.status (c.a.q.event 24) (c.a.q.event 32)) := by
  have entry := childEntry e resume h safe
  have result := childStatus e h safe seen

  obtain ⟨u,run,stable,val,mem⟩ := CheckAddr.RISCV64.closed_refinement entry.boundary entry.loaded entry.pc entry.stateArg entry.link
  have same : Same c p s u := by
    intro a ha off
    rw [mem];exact h.same a ha off
  refine ⟨u,⟨entry,run.serial⟩,⟨extendStable h.stable stable,loaded e same,childPC run.serial⟩,
    (stable.1.registers .x2 rfl).trans h.sp,?_,same,mem.trans h.mem⟩
  exact val.trans (congrArg some result)

theorem CallRun.unique (h : CallRun c p s t) (k : CallRun c p s u) : t = u := by
  have termination : CheckAddr.RISCV64.TerminationClaim := CheckAddr.RISCV64.equal.termination

  obtain ⟨w,_,_,unique⟩ := termination _ _ _ h.entry
  exact (unique t _ h.run).1.trans (unique u _ k.run).1.symm

end Libp2p.CheckEvent.RISCV64
