import Proofs.CtlPruneRISCV64Select
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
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
variable {pos i : Nat}

theorem invoke (e : Boundary c p s) (h : Selected c p s t pos i)
    (active : joined (c.a.q.row i)) :
    ∃ u, Segment c.base c.caller t (removeEvents c) u ∧ Removing c p s u pos i := by
  have pc := h.ipAt
  rw [if_pos active] at pc
  let m87 := t
  have l87 : Live c p s m87 87 := ⟨h.stable,loaded e h.frame,pc⟩
  have p87_2 : m87.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m87,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok87 : c.access (c.frame+16) 8 := (.inl ⟨rfl,(.inl (.inr (.inl rfl)))⟩)
  have value87 : loadWord p m87 (c.frame+16) = c.a.request := by
    rw [readView];exact h.saved.request
  let m88 := advanceRegister c.base 87 m87 .x12 (c.a.request)
  obtain ⟨h87,l88⟩ := l87.load (j:=88) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.request) e
    (.Regidx 2) (.Regidx 12) 16 .x12 id rfl ok87 (e.readAligned _ _ ok87) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p87_2)) value87 put12 rfl (by decide) rfl
  have r87 : Recorded c (event c.base 87 (some (c.frame+16,8))) m87 m88 := by
    apply h87.recorded
    change event c.base 87 ((m87.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p87_2]; rfl
  have p88_12 : m88.regs.get? .x12 = some (c.a.request) := by
    simp (disch := decide) only [m88,m87,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex88 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 88 m88) _ (.Regidx 12) (.Regidx 12) .ADDI (c.a.request) 32
    (reg12 _ _ ((prepare_read (by decide)).trans p88_12)) (put12 _ _)
  let m89 := advanceRegister c.base 88 m88 .x12 (c.a.request+32)
  obtain ⟨h88,l89⟩ := l88.writeReg (j:=89) e .x12 (c.a.request+32) rfl (by decide) rfl ex88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  have p89_12 : m89.regs.get? .x12 = some (c.a.request+32) := by
    simp (disch := decide) only [m89,m88,m87,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex89 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 89 m89) _ (.Regidx 12) (.Regidx 13) .ADDI (c.a.request+32) 8
    (reg12 _ _ ((prepare_read (by decide)).trans p89_12)) (put13 _ _)
  let m90 := advanceRegister c.base 89 m89 .x13 (c.a.request+32+8)
  obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x13 (c.a.request+32+8) rfl (by decide) rfl ex89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  obtain ⟨call,stable⟩ := transferRemove e l90
  let u := enterRemove c.base m90
  have r90 : Recorded c (event c.base 90) m90 u := call.recorded rfl
  refine ⟨u,?_,⟨⟨stable,h.frame,h.saved⟩,read_put _ _ _,?_,?_,?_,?_,?_,?_,h.fresh⟩⟩
  · exact (r87 (r88 (r89 (r90 (.done _)))))
  · simp (disch := decide) only [u,enterRemove_other,m90,m89,m88,m87,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,BitVec.add_assoc]
  · unfold u enterRemove
    rw [read_put_other _ _ _ _ (by decide),read_put,linkRemove]
  all_goals simp (disch := decide) only [u,enterRemove_other,m90,m89,m88,m87,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,BitVec.add_assoc]
  all_goals rfl

end Libp2p.CtlPrune.RISCV64
