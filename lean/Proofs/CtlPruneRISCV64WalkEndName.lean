import Proofs.CtlPruneRISCV64Tracking
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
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
variable {pos i j : Nat}

theorem takeEndName (e : Boundary c p s) (h : Comparing c p s t pos i j)
    (last : j = (fields c.a.q).size.toNat) :
    ∃ u, Segment c.base c.caller t (matchedEvents c) u ∧ Tracking c p s u pos i (c.base+332) := by
  have finish := sizeWord last
  let m71 := t
  have l71 : Live c p s m71 71 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p71_13 : m71.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m71,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have p71_14 : m71.regs.get? .x14 = some ((fields c.a.q).size) := by
    simp (disch := decide) only [m71,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,show (7:Word) = 7#64 from rfl]
  have run71 := (stepBranch (j:=83) (k:=72) e l71 48
    (.Regidx 13) (.Regidx 14) .BEQ (word j) ((fields c.a.q).size) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p71_13)) (reg14 _ _ ((prepare_read (by decide)).trans p71_14))).1
  have test71 : BehaviourPenalty.RISCV64.branchTaken .BEQ (word j) ((fields c.a.q).size) = true := by
    exact beq_iff_eq.mpr finish
  rw [test71] at run71
  let m83 := redirect c.base 71 83 m71
  obtain ⟨h71,l83⟩ := l71.taken (j:=83) e run71
  have r71 : Recorded c (event c.base 71) m71 m83 := h71.recorded rfl
  refine ⟨m83,?_,⟨⟨⟨⟨l83.stable,h.frame,h.saved⟩,l83.pc,?_⟩,h.fresh⟩,?_,?_,?_,?_,?_⟩⟩
  · exact (r71 (.done _))
  all_goals simp (disch := decide) only [m83,m71,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,h.text,h.index,id,cellNext,topicNext,indexStep]

end Libp2p.CtlPrune.RISCV64
