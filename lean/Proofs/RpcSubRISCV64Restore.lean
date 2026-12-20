import Proofs.RpcSubRISCV64Enter
import Requirements.RpcSubRISCV64Closing
noncomputable section

namespace Libp2p.RpcSub.RISCV64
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

theorem finish (e : Boundary c p s) (h : At c p s t (c.base+924)) :
    ∃ u, Segment c.base c.caller t (restoreEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 0#64 ∧
      Same c p s u ∧ (view p u) = (view p t) := by
  let m231 := t
  have sp := h.stack
  have l231 : Live c p s m231 231 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex231 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 231 m231) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  have same231 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same231] at ex231
  let m232 := advanceRegister c.base 231 m231 .x10 (0#64)
  obtain ⟨h231,l232⟩ := l231.writeReg (j:=232) e .x10 (0#64) rfl (by decide) rfl ex231
  have r231 : Recorded c (event c.base 231) m231 m232 := h231.recorded rfl
  have p232_2 : m232.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m232,m231,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok232 : c.access (c.frame+8) 8 := ⟨rfl,.inl ⟨8,by decide,by decide,by decide,rfl⟩⟩
  have value232 : loadWord p m232 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m233 := advanceRegister c.base 232 m232 .x1 (c.caller)
  obtain ⟨h232,l233⟩ := l232.load (j:=233) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok232 (e.readAligned _ _ ok232) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p232_2)) value232 write_x1 rfl (by decide) rfl
  have r232 : Recorded c (event c.base 232 (some (c.frame+8,8))) m232 m233 := by
    apply h232.recorded
    change event c.base 232 ((m232.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p232_2]; rfl
  have p233_2 : m233.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m233,m232,m231,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p233_1 : m233.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m233,m232,m231,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p233_10 : m233.regs.get? .x10 = some 0#64 := by
    simp (disch := decide) only [m233,m232,m231,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 233 m233).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p233_2
  have ex := execute_stack_adjust (prepared c.base 233 m233) c.frame 640#12 stack
  have eq : c.frame + (640#12).signExtend 64 = c.stack := by
    change c.stack - 640 + 640 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 233 m233 .x2 c.stack
  obtain ⟨step233,l'⟩ := l233.writeReg (j:=234) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 233) m233 w := step233.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p233_1]
  have prep : Stable p s (prepared c.base 234 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 234 w) c.caller (sequentialTarget c.base 234)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 234) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r231 (r232 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,rfl⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p233_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p233_10]

theorem shortReturn (e : Boundary c p s) (h : At c p s t (c.base+928)) (status : t.regs.get? .x10 = some (1#64)) :
    ∃ u, Segment c.base c.caller t (shortEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 1#64 ∧
      Same c p s u ∧ (view p u) = (view p t) := by
  let m232 := t
  have sp := h.stack
  have l232 : Live c p s m232 232 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p232_2 : m232.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m232,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok232 : c.access (c.frame+8) 8 := ⟨rfl,.inl ⟨8,by decide,by decide,by decide,rfl⟩⟩
  have value232 : loadWord p m232 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m233 := advanceRegister c.base 232 m232 .x1 (c.caller)
  obtain ⟨h232,l233⟩ := l232.load (j:=233) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok232 (e.readAligned _ _ ok232) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p232_2)) value232 write_x1 rfl (by decide) rfl
  have r232 : Recorded c (event c.base 232 (some (c.frame+8,8))) m232 m233 := by
    apply h232.recorded
    change event c.base 232 ((m232.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p232_2]; rfl
  have p233_2 : m233.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m233,m232,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p233_1 : m233.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m233,m232,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p233_10 : m233.regs.get? .x10 = some 1#64 := by
    simp (disch := decide) only [m233,m232,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 233 m233).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p233_2
  have ex := execute_stack_adjust (prepared c.base 233 m233) c.frame 640#12 stack
  have eq : c.frame + (640#12).signExtend 64 = c.stack := by
    change c.stack - 640 + 640 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 233 m233 .x2 c.stack
  obtain ⟨step233,l'⟩ := l233.writeReg (j:=234) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 233) m233 w := step233.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p233_1]
  have prep : Stable p s (prepared c.base 234 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 234 w) c.caller (sequentialTarget c.base 234)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 234) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r232 (r (last (.done _))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,rfl⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p233_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p233_10]

end Libp2p.RpcSub.RISCV64
