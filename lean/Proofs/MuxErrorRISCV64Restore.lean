import Proofs.MuxErrorRISCV64Enter
import Requirements.MuxErrorRISCV64Closing
noncomputable section

namespace Libp2p.MuxError.RISCV64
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

theorem finish (e : Boundary c p s) (h : At c p s t (c.base+32)) :
    ∃ u, Segment c.base c.caller t (restoreEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 0#64 ∧
      Same c p s u ∧ (view p u) = (view p t) := by
  let m8 := t
  have sp := h.stack
  have l8 : Live c p s m8 8 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex8 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 8 m8) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  have same8 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same8] at ex8
  let m9 := advanceRegister c.base 8 m8 .x10 (0#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x10 (0#64) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have p9_2 : m9.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m9,m8,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok9 : c.access (c.frame+8) 8 := ⟨rfl,.inl ⟨8,by decide,by decide,by decide,rfl⟩⟩
  have value9 : loadWord p m9 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m10 := advanceRegister c.base 9 m9 .x1 (c.caller)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok9 (e.readAligned _ _ ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p9_2)) value9 write_x1 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+8,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p9_2]; rfl
  have p10_2 : m10.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p10_1 : m10.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p10_10 : m10.regs.get? .x10 = some 0#64 := by
    simp (disch := decide) only [m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 10 m10).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p10_2
  have ex := execute_stack_adjust (prepared c.base 10 m10) c.frame 32#12 stack
  have eq : c.frame + (32#12).signExtend 64 = c.stack := by
    change c.stack - 32 + 32 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 10 m10 .x2 c.stack
  obtain ⟨step10,l'⟩ := l10.writeReg (j:=11) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 10) m10 w := step10.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p10_1]
  have prep : Stable p s (prepared c.base 11 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 11 w) c.caller (sequentialTarget c.base 11)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 11) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r8 (r9 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,rfl⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p10_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p10_10]

end Libp2p.MuxError.RISCV64
