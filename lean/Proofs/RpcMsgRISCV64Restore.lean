import Proofs.RpcMsgRISCV64Enter
import Requirements.RpcMsgRISCV64Closing
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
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

theorem finish (e : Boundary c p s) (h : At c p s t (c.base+992)) :
    ∃ u, Segment c.base c.caller t (restoreEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 0#64 ∧
      Same c p s u ∧ (view p u) = (view p t) := by
  let m248 := t
  have sp := h.stack
  have l248 : Live c p s m248 248 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex248 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 248 m248) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  have same248 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same248] at ex248
  let m249 := advanceRegister c.base 248 m248 .x10 (0#64)
  obtain ⟨h248,l249⟩ := l248.writeReg (j:=249) e .x10 (0#64) rfl (by decide) rfl ex248
  have r248 : Recorded c (event c.base 248) m248 m249 := h248.recorded rfl
  have p249_2 : m249.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m249,m248,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok249 : c.access (c.frame+8) 8 := ⟨rfl,.inl ⟨8,by decide,by decide,by decide,rfl⟩⟩
  have value249 : loadWord p m249 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m250 := advanceRegister c.base 249 m249 .x1 (c.caller)
  obtain ⟨h249,l250⟩ := l249.load (j:=250) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok249 (e.readAligned _ _ ok249) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p249_2)) value249 write_x1 rfl (by decide) rfl
  have r249 : Recorded c (event c.base 249 (some (c.frame+8,8))) m249 m250 := by
    apply h249.recorded
    change event c.base 249 ((m249.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p249_2]; rfl
  have p250_2 : m250.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p250_1 : m250.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p250_10 : m250.regs.get? .x10 = some 0#64 := by
    simp (disch := decide) only [m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 250 m250).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p250_2
  have ex := execute_stack_adjust (prepared c.base 250 m250) c.frame 640#12 stack
  have eq : c.frame + (640#12).signExtend 64 = c.stack := by
    change c.stack - 640 + 640 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 250 m250 .x2 c.stack
  obtain ⟨step250,l'⟩ := l250.writeReg (j:=251) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 250) m250 w := step250.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p250_1]
  have prep : Stable p s (prepared c.base 251 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 251 w) c.caller (sequentialTarget c.base 251)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 251) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r248 (r249 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,rfl⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p250_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p250_10]

theorem shortReturn (e : Boundary c p s) (h : At c p s t (c.base+996)) (status : t.regs.get? .x10 = some (1#64)) :
    ∃ u, Segment c.base c.caller t (shortEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 1#64 ∧
      Same c p s u ∧ (view p u) = (view p t) := by
  let m249 := t
  have sp := h.stack
  have l249 : Live c p s m249 249 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p249_2 : m249.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m249,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok249 : c.access (c.frame+8) 8 := ⟨rfl,.inl ⟨8,by decide,by decide,by decide,rfl⟩⟩
  have value249 : loadWord p m249 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m250 := advanceRegister c.base 249 m249 .x1 (c.caller)
  obtain ⟨h249,l250⟩ := l249.load (j:=250) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok249 (e.readAligned _ _ ok249) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p249_2)) value249 write_x1 rfl (by decide) rfl
  have r249 : Recorded c (event c.base 249 (some (c.frame+8,8))) m249 m250 := by
    apply h249.recorded
    change event c.base 249 ((m249.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p249_2]; rfl
  have p250_2 : m250.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m250,m249,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p250_1 : m250.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m250,m249,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p250_10 : m250.regs.get? .x10 = some 1#64 := by
    simp (disch := decide) only [m250,m249,status,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 250 m250).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p250_2
  have ex := execute_stack_adjust (prepared c.base 250 m250) c.frame 640#12 stack
  have eq : c.frame + (640#12).signExtend 64 = c.stack := by
    change c.stack - 640 + 640 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 250 m250 .x2 c.stack
  obtain ⟨step250,l'⟩ := l250.writeReg (j:=251) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 250) m250 w := step250.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p250_1]
  have prep : Stable p s (prepared c.base 251 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 251 w) c.caller (sequentialTarget c.base 251)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 251) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r249 (r (last (.done _))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,rfl⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p250_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p250_10]

end Libp2p.RpcMsg.RISCV64
