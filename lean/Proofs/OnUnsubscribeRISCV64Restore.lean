import Proofs.OnUnsubscribeRISCV64Position
import Requirements.OnUnsubscribeRISCV64Closing
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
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

theorem finish (e : Boundary c p s) (h : At c p s t (c.base+428)) :
    ∃ u, Segment c.base c.caller t (restoreEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 0#64 ∧
      Same c p s u ∧ (view p u) = (view p t) := by
  let m107 := t
  have sp := h.stack
  have l107 : Live c p s m107 107 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex107 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 107 m107) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  have same107 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same107] at ex107
  let m108 := advanceRegister c.base 107 m107 .x10 (0#64)
  obtain ⟨h107,l108⟩ := l107.writeReg (j:=108) e .x10 (0#64) rfl (by decide) rfl ex107
  have r107 : Recorded c (event c.base 107) m107 m108 := h107.recorded rfl
  have p108_2 : m108.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m108,m107,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok108 : c.access (c.frame+8) 8 := (.inl ⟨rfl,(.inl (.inl rfl))⟩)
  have value108 : loadWord p m108 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m109 := advanceRegister c.base 108 m108 .x1 (c.caller)
  obtain ⟨h108,l109⟩ := l108.load (j:=109) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok108 (e.readAligned _ _ ok108) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p108_2)) value108 write_x1 rfl (by decide) rfl
  have r108 : Recorded c (event c.base 108 (some (c.frame+8,8))) m108 m109 := by
    apply h108.recorded
    change event c.base 108 ((m108.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p108_2]; rfl
  have p109_2 : m109.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m109,m108,m107,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p109_1 : m109.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m109,m108,m107,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p109_10 : m109.regs.get? .x10 = some 0#64 := by
    simp (disch := decide) only [m109,m108,m107,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 109 m109).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p109_2
  have ex := execute_stack_adjust (prepared c.base 109 m109) c.frame 128#12 stack
  have eq : c.frame + (128#12).signExtend 64 = c.stack := by
    change c.stack - 128 + 128 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 109 m109 .x2 c.stack
  obtain ⟨step109,l'⟩ := l109.writeReg (j:=110) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 109) m109 w := step109.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p109_1]
  have prep : Stable p s (prepared c.base 110 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 110 w) c.caller (sequentialTarget c.base 110)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 110) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r107 (r108 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,rfl⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p109_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p109_10]

end Libp2p.OnUnsubscribe.RISCV64
