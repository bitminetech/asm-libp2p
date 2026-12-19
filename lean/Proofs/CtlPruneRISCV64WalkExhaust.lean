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

theorem takeExhaust (e : Boundary c p s) (h : Tracking c p s t pos i (c.base+256))
    (last : i = c.a.q.count) :
    ∃ u, Segment c.base c.caller t (doneEvents c) u ∧ Looking c p s u pos (c.base+396) := by
  have empty : word (c.a.q.count - i) = 0#64 := by simp [last,word]
  let m64 := t
  have l64 : Live c p s m64 64 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p64_16 : m64.regs.get? .x16 = some (word (c.a.q.count - i)) := by
    simp (disch := decide) only [m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,show (7:Word) = 7#64 from rfl]
  have run64 := (stepBranch (j:=99) (k:=65) e l64 140
    (.Regidx 16) (.Regidx 0) .BEQ (word (c.a.q.count - i)) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p64_16)) rfl).1
  have test64 : BehaviourPenalty.RISCV64.branchTaken .BEQ (word (c.a.q.count - i)) (0#64) = true := by
    exact beq_iff_eq.mpr empty
  rw [test64] at run64
  let m99 := redirect c.base 64 99 m64
  obtain ⟨h64,l99⟩ := l64.taken (j:=99) e run64
  have r64 : Recorded c (event c.base 64) m64 m99 := h64.recorded rfl
  refine ⟨m99,?_,⟨⟨⟨l99.stable,h.frame,h.saved⟩,l99.pc,?_⟩,h.fresh⟩⟩
  · exact (r64 (.done _))
  all_goals simp (disch := decide) only [m99,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,id,cellNext,topicNext,indexStep]

end Libp2p.CtlPrune.RISCV64
