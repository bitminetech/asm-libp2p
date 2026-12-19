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

theorem takeEndName (e : Boundary c p s) (h : Comparing c p s t i j)
    (last : j = c.a.q.name.length) :
    ∃ u, Segment c.base c.caller t (matchedEvents c) u ∧ Tracking c p s u i (c.base+116) := by
  have finish := congrArg word last
  let m17 := t
  have l17 : Live c p s m17 17 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p17_13 : m17.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have p17_14 : m17.regs.get? .x14 = some (word c.a.q.name.length) := by
    simp (disch := decide) only [m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have run17 := (stepBranch (j:=29) (k:=18) e l17 48
    (.Regidx 13) (.Regidx 14) .BEQ (word j) (word c.a.q.name.length) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p17_13)) (reg14 _ _ ((prepare_read (by decide)).trans p17_14))).1
  have test17 : BehaviourPenalty.RISCV64.branchTaken .BEQ (word j) (word c.a.q.name.length) = true := by
    exact beq_iff_eq.mpr finish
  rw [test17] at run17
  let m29 := redirect c.base 17 29 m17
  obtain ⟨h17,l29⟩ := l17.taken (j:=29) e run17
  have r17 : Recorded c (event c.base 17) m17 m29 := h17.recorded rfl
  refine ⟨m29,?_,⟨⟨⟨⟨l29.stable,h.frame,h.saved⟩,l29.pc,?_⟩,h.fresh,h.untouched⟩,?_,?_,?_,?_,?_⟩⟩
  · exact (r17 (.done _))
  all_goals simp (disch := decide) only [m29,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,id,topicNext,indexStep]

end Libp2p.OnUnsubscribe.RISCV64
