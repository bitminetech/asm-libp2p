import Proofs.OnUnsubscribeRISCV64Position
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem visitEnd (e : Boundary c p s) (h : Visiting c p s t i c.a.q.peers) :
    ∃ u, Segment c.base c.caller t (moreEvents c) u ∧ Finished c p s u i := by
  let m56 := t
  have l56 : Live c p s m56 56 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have noneLeft : t.regs.get? .x15 = some 0#64 := by simpa [word] using h.remaining
  have p56_15 : m56.regs.get? .x15 = some (0#64) := by
    simp (disch := decide) only [m56,advance_known,advance_other,store_other,redirected,proceeded,h.stack,noneLeft,show (7:Word) = 7#64 from rfl]
  have run56 := (stepBranch (j:=91) (k:=57) e l56 140
    (.Regidx 15) (.Regidx 0) .BEQ (0#64) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p56_15)) rfl).1
  have test56 : BehaviourPenalty.RISCV64.branchTaken .BEQ (0#64) (0#64) = true := by
    rfl
  rw [test56] at run56
  let m91 := redirect c.base 56 91 m56
  obtain ⟨h56,l91⟩ := l56.taken (j:=91) e run56
  have r56 : Recorded c (event c.base 56) m56 m91 := h56.recorded rfl
  refine ⟨m91,?_,⟨⟨⟨l91.stable,h.frame,h.saved⟩,l91.pc,?_⟩,h.rack,h.prior⟩⟩
  · exact (r56 (.done _))
  all_goals simp (disch := decide) only [m91,m56,advance_known,advance_other,store_other,redirected,proceeded,h.stack,noneLeft,id,cellNext,indexStep]

end Libp2p.OnUnsubscribe.RISCV64
