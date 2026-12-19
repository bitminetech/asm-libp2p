import Proofs.OnUnsubscribeRISCV64Tracking
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem takeExhaust (e : Boundary c p s) (h : Tracking c p s t i (c.base+40))
    (last : i = c.a.q.count) :
    ∃ u, Segment c.base c.caller t (doneEvents c) u ∧ Looking c p s u (c.base+428) := by
  have empty : word (c.a.q.count - i) = 0#64 := by simp [last,word]
  let m10 := t
  have l10 : Live c p s m10 10 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p10_16 : m10.regs.get? .x16 = some (word (c.a.q.count - i)) := by
    simp (disch := decide) only [m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,show (7:Word) = 7#64 from rfl]
  have run10 := (stepBranch (j:=107) (k:=11) e l10 388
    (.Regidx 16) (.Regidx 0) .BEQ (word (c.a.q.count - i)) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p10_16)) rfl).1
  have test10 : BehaviourPenalty.RISCV64.branchTaken .BEQ (word (c.a.q.count - i)) (0#64) = true := by
    exact beq_iff_eq.mpr empty
  rw [test10] at run10
  let m107 := redirect c.base 10 107 m10
  obtain ⟨h10,l107⟩ := l10.taken (j:=107) e run10
  have r10 : Recorded c (event c.base 10) m10 m107 := h10.recorded rfl
  refine ⟨m107,?_,⟨⟨⟨l107.stable,h.frame,h.saved⟩,l107.pc,?_⟩,h.fresh,h.untouched⟩⟩
  · exact (r10 (.done _))
  all_goals simp (disch := decide) only [m107,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,id,topicNext,indexStep]

end Libp2p.OnUnsubscribe.RISCV64
