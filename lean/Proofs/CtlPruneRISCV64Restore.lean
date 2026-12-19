import Proofs.CtlPruneRISCV64Backoff
import Requirements.CtlPruneRISCV64Closing
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
open MplexHeader.RISCV64 (execute_stack_adjust execute_saved_return)

theorem finish (e : Boundary c p s) {pos : Nat} {dest : Word} (h : Returning c p s t pos dest) :
    ∃ u, Segment c.base c.caller t (restoreEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 0#64 ∧
      Same c p s u ∧ Output .riscv64 c.a (view p u).read64 := by
  let m99 := t
  have sp := h.stack
  have l99 : Live c p s m99 99 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex99 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 99 m99) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  have same99 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same99] at ex99
  let m100 := advanceRegister c.base 99 m99 .x10 (0#64)
  obtain ⟨h99,l100⟩ := l99.writeReg (j:=100) e .x10 (0#64) rfl (by decide) rfl ex99
  have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
  have p100_2 : m100.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m100,m99,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok100 : c.access (c.frame+8) 8 := (.inl ⟨rfl,(.inl (.inl rfl))⟩)
  have value100 : loadWord p m100 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m101 := advanceRegister c.base 100 m100 .x1 (c.caller)
  obtain ⟨h100,l101⟩ := l100.load (j:=101) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok100 (e.readAligned _ _ ok100) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p100_2)) value100 write_x1 rfl (by decide) rfl
  have r100 : Recorded c (event c.base 100 (some (c.frame+8,8))) m100 m101 := by
    apply h100.recorded
    change event c.base 100 ((m100.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p100_2]; rfl
  have p101_2 : m101.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m101,m100,m99,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p101_1 : m101.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m101,m100,m99,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p101_10 : m101.regs.get? .x10 = some 0#64 := by
    simp (disch := decide) only [m101,m100,m99,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 101 m101).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p101_2
  have ex := execute_stack_adjust (prepared c.base 101 m101) c.frame 128#12 stack
  have eq : c.frame + (128#12).signExtend 64 = c.stack := by
    change c.stack - 128 + 128 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 101 m101 .x2 c.stack
  obtain ⟨step101,l'⟩ := l101.writeReg (j:=102) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 101) m101 w := step101.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p101_1]
  have prep : Stable p s (prepared c.base 102 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 102 w) c.caller (sequentialTarget c.base 102)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 102) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r99 (r100 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,h.output⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p101_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p101_10]

end Libp2p.CtlPrune.RISCV64
