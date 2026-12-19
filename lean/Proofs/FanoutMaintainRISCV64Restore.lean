import Proofs.FanoutMaintainRISCV64Stop
import Requirements.FanoutMaintainRISCV64Closing
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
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

theorem finish (e : Boundary c p s) {d : Nat} (h : At c p s t (c.base+400) d)
    (data : Output c.a (view p t).read64 (view p t).read32) :
    ∃ u, Segment c.base c.caller t (restoreEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 0#64 ∧ Same c p s u ∧
      Output c.a (view p u).read64 (view p u).read32 := by
  let m100 := t
  have sp := h.stack
  have l100 : Live c p s m100 100 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex100 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 100 m100) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  have same100 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same100] at ex100
  let m101 := advanceRegister c.base 100 m100 .x10 (0#64)
  obtain ⟨h100,l101⟩ := l100.writeReg (j:=101) e .x10 (0#64) rfl (by decide) rfl ex100
  have r100 : Recorded c (event c.base 100) m100 m101 := h100.recorded rfl
  have p101_2 : m101.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m101,m100,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok101 : c.access (c.frame+88) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))⟩)
  have value101 : loadWord p m101 (c.frame+88) = c.caller := by
    rw [readView]; exact h.saved.link
  let m102 := advanceRegister c.base 101 m101 .x1 (c.caller)
  obtain ⟨h101,l102⟩ := l101.load (j:=102) (ptr:=c.frame) (a:=c.frame+88) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 88 .x1 id rfl ok101 (e.readAligned _ _ ok101) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p101_2)) value101 write_x1 rfl (by decide) rfl
  have r101 : Recorded c (event c.base 101 (some (c.frame+88,8))) m101 m102 := by
    apply h101.recorded
    change event c.base 101 ((m101.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p101_2]; rfl
  have p102_2 : m102.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m102,m101,m100,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p102_1 : m102.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m102,m101,m100,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p102_10 : m102.regs.get? .x10 = some 0#64 := by
    simp (disch := decide) only [m102,m101,m100,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 102 m102).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p102_2
  have ex := execute_stack_adjust (prepared c.base 102 m102) c.frame 96#12 stack
  have eq : c.frame + (96#12).signExtend 64 = c.stack := by
    change c.stack - 96 + 96 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 102 m102 .x2 c.stack
  obtain ⟨step102,l'⟩ := l102.writeReg (j:=103) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 102) m102 w := step102.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p102_1]
  have prep : Stable p s (prepared c.base 103 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 103 w) c.caller (sequentialTarget c.base 103)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 103) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r100 (r101 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,data⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p102_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p102_10]

end Libp2p.FanoutMaintain.RISCV64
