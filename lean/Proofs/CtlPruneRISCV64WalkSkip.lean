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

theorem takeSkip (e : Boundary c p s) (h : Tracking c p s t pos i (c.base+316))
    (hi : i < c.a.q.count) :
    ∃ u, Segment c.base c.caller t (skipEvents c) u ∧ Tracking c p s u pos (i+1) (c.base+256) := by
  let m79 := t
  have l79 : Live c p s m79 79 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p79_10 : m79.regs.get? .x10 = some (c.a.cell i) := by
    simp (disch := decide) only [m79,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ex79 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 79 m79) _ (.Regidx 10) (.Regidx 10) .ADDI (c.a.cell i) 64
    (reg10 _ _ ((prepare_read (by decide)).trans p79_10)) (put10 _ _)
  let m80 := advanceRegister c.base 79 m79 .x10 (c.a.cell i + 64)
  obtain ⟨h79,l80⟩ := l79.writeReg (j:=80) e .x10 (c.a.cell i + 64) rfl (by decide) rfl ex79
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
  have p80_11 : m80.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m80,advance_known,advance_other,store_other,redirected,proceeded,m79,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ex80 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 80 m80) _ (.Regidx 11) (.Regidx 11) .ADDI (c.a.topic i) 456
    (reg11 _ _ ((prepare_read (by decide)).trans p80_11)) (put11 _ _)
  let m81 := advanceRegister c.base 80 m80 .x11 (c.a.topic i + 456)
  obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x11 (c.a.topic i + 456) rfl (by decide) rfl ex80
  have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
  have p81_16 : m81.regs.get? .x16 = some (word (c.a.q.count - i)) := by
    simp (disch := decide) only [m81,advance_known,advance_other,store_other,redirected,proceeded,m80,m79,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ex81 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 81 m81) _ (.Regidx 16) (.Regidx 16) .ADDI (word (c.a.q.count - i)) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p81_16)) (put16 _ _)
  have sub : BehaviourPenalty.RISCV64.immediateResult .ADDI (word (c.a.q.count - i)) 4095 =
      word (c.a.q.count - i) - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [sub] at ex81
  let m82 := advanceRegister c.base 81 m81 .x16 (word (c.a.q.count - i) - 1)
  obtain ⟨h81,l82⟩ := l81.writeReg (j:=82) e .x16 (word (c.a.q.count - i) - 1) rfl (by decide) rfl ex81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  let m64 := redirect c.base 82 64 m82
  obtain ⟨h82,l64⟩ := stepJump (j:=64) e l82 2097080 rfl rfl
  have r82 : Recorded c (event c.base 82) m82 m64 := h82.recorded rfl
  refine ⟨m64,?_,⟨⟨⟨⟨l64.stable,h.frame,h.saved⟩,l64.pc,?_⟩,h.fresh⟩,?_,?_,?_,?_,?_⟩⟩
  · exact (r79 (r80 (r81 (r82 (.done _)))))
  all_goals simp (disch := decide) only [m64,m82,m81,m80,m79,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,id,cellNext,topicNext,indexStep,countStep c.a.q hi]

end Libp2p.CtlPrune.RISCV64
