import Proofs.OnDialFailedRISCV64Enter
import Requirements.OnDialFailedRISCV64Closing
noncomputable section

namespace Libp2p.OnDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
open MplexHeader.RISCV64 (execute_stack_adjust execute_saved_return)

theorem finish (e : Boundary c p s) (h : At c p s t (c.base+116)) :
    ∃ u, Segment c.base c.caller t (restoreEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 0#64 ∧
      Same c p s u ∧ (view p u) = (view p t) := by
  let m29 := t
  have sp := h.stack
  have l29 : Live c p s m29 29 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex29 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 29 m29) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  have same29 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same29] at ex29
  let m30 := advanceRegister c.base 29 m29 .x10 (0#64)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x10 (0#64) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have p30_2 : m30.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok30 : c.access (c.frame+8) 8 := ⟨rfl,.inl ⟨8,by decide,by decide,by decide,rfl⟩⟩
  have value30 : loadWord p m30 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m31 := advanceRegister c.base 30 m30 .x1 (c.caller)
  obtain ⟨h30,l31⟩ := l30.load (j:=31) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok30 (e.readAligned _ _ ok30) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p30_2)) value30 write_x1 rfl (by decide) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+8,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p30_2]; rfl
  have p31_2 : m31.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p31_1 : m31.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p31_10 : m31.regs.get? .x10 = some 0#64 := by
    simp (disch := decide) only [m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 31 m31).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p31_2
  have ex := execute_stack_adjust (prepared c.base 31 m31) c.frame 64#12 stack
  have eq : c.frame + (64#12).signExtend 64 = c.stack := by
    change c.stack - 64 + 64 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 31 m31 .x2 c.stack
  obtain ⟨step31,l'⟩ := l31.writeReg (j:=32) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 31) m31 w := step31.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p31_1]
  have prep : Stable p s (prepared c.base 32 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 32 w) c.caller (sequentialTarget c.base 32)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 32) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r29 (r30 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,rfl⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p31_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p31_10]

end Libp2p.OnDialFailed.RISCV64
