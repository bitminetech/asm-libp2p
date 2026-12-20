import Proofs.RpcPartialRISCV64Enter
import Requirements.RpcPartialRISCV64Closing
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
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

theorem finish (e : Boundary c p s) (h : At c p s t (c.base+764)) :
    ∃ u, Segment c.base c.caller t (restoreEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 0#64 ∧
      Same c p s u ∧ (view p u) = (view p t) := by
  let m191 := t
  have sp := h.stack
  have l191 : Live c p s m191 191 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex191 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 191 m191) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  have same191 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same191] at ex191
  let m192 := advanceRegister c.base 191 m191 .x10 (0#64)
  obtain ⟨h191,l192⟩ := l191.writeReg (j:=192) e .x10 (0#64) rfl (by decide) rfl ex191
  have r191 : Recorded c (event c.base 191) m191 m192 := h191.recorded rfl
  have p192_2 : m192.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m192,m191,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok192 : c.access (c.frame+8) 8 := ⟨rfl,.inl ⟨8,by decide,by decide,by decide,rfl⟩⟩
  have value192 : loadWord p m192 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m193 := advanceRegister c.base 192 m192 .x1 (c.caller)
  obtain ⟨h192,l193⟩ := l192.load (j:=193) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok192 (e.readAligned _ _ ok192) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p192_2)) value192 write_x1 rfl (by decide) rfl
  have r192 : Recorded c (event c.base 192 (some (c.frame+8,8))) m192 m193 := by
    apply h192.recorded
    change event c.base 192 ((m192.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p192_2]; rfl
  have p193_2 : m193.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m193,m192,m191,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p193_1 : m193.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m193,m192,m191,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p193_10 : m193.regs.get? .x10 = some 0#64 := by
    simp (disch := decide) only [m193,m192,m191,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 193 m193).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p193_2
  have ex := execute_stack_adjust (prepared c.base 193 m193) c.frame 496#12 stack
  have eq : c.frame + (496#12).signExtend 64 = c.stack := by
    change c.stack - 496 + 496 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 193 m193 .x2 c.stack
  obtain ⟨step193,l'⟩ := l193.writeReg (j:=194) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 193) m193 w := step193.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p193_1]
  have prep : Stable p s (prepared c.base 194 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 194 w) c.caller (sequentialTarget c.base 194)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 194) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r191 (r192 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,rfl⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p193_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p193_10]

theorem shortReturn (e : Boundary c p s) (h : At c p s t (c.base+768)) (status : t.regs.get? .x10 = some (1#64)) :
    ∃ u, Segment c.base c.caller t (shortEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 1#64 ∧
      Same c p s u ∧ (view p u) = (view p t) := by
  let m192 := t
  have sp := h.stack
  have l192 : Live c p s m192 192 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p192_2 : m192.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m192,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok192 : c.access (c.frame+8) 8 := ⟨rfl,.inl ⟨8,by decide,by decide,by decide,rfl⟩⟩
  have value192 : loadWord p m192 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m193 := advanceRegister c.base 192 m192 .x1 (c.caller)
  obtain ⟨h192,l193⟩ := l192.load (j:=193) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok192 (e.readAligned _ _ ok192) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p192_2)) value192 write_x1 rfl (by decide) rfl
  have r192 : Recorded c (event c.base 192 (some (c.frame+8,8))) m192 m193 := by
    apply h192.recorded
    change event c.base 192 ((m192.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p192_2]; rfl
  have p193_2 : m193.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m193,m192,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p193_1 : m193.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m193,m192,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p193_10 : m193.regs.get? .x10 = some 1#64 := by
    simp (disch := decide) only [m193,m192,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 193 m193).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p193_2
  have ex := execute_stack_adjust (prepared c.base 193 m193) c.frame 496#12 stack
  have eq : c.frame + (496#12).signExtend 64 = c.stack := by
    change c.stack - 496 + 496 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 193 m193 .x2 c.stack
  obtain ⟨step193,l'⟩ := l193.writeReg (j:=194) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 193) m193 w := step193.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p193_1]
  have prep : Stable p s (prepared c.base 194 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 194 w) c.caller (sequentialTarget c.base 194)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 194) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r192 (r (last (.done _))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,rfl⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p193_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p193_10]

end Libp2p.RpcPartial.RISCV64
