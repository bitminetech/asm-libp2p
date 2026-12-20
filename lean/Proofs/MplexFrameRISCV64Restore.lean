import Proofs.MplexFrameRISCV64Enter
import Requirements.MplexFrameRISCV64Closing
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.RISCV64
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

theorem finish (e : Boundary c p s) (h : At c p s t (c.base+736)) :
    ∃ u, Segment c.base c.caller t (restoreEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some 0#64 ∧
      Same c p s u ∧ (view p u) = (view p t) := by
  let m184 := t
  have sp := h.stack
  have l184 : Live c p s m184 184 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex184 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 184 m184) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  have same184 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same184] at ex184
  let m185 := advanceRegister c.base 184 m184 .x10 (0#64)
  obtain ⟨h184,l185⟩ := l184.writeReg (j:=185) e .x10 (0#64) rfl (by decide) rfl ex184
  have r184 : Recorded c (event c.base 184) m184 m185 := h184.recorded rfl
  have p185_2 : m185.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m185,m184,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok185 : c.access (c.frame+8) 8 := ⟨rfl,.inl ⟨8,by decide,by decide,by decide,rfl⟩⟩
  have value185 : loadWord p m185 (c.frame+8) = c.caller := by
    rw [readView]; exact h.saved.link
  let m186 := advanceRegister c.base 185 m185 .x1 (c.caller)
  obtain ⟨h185,l186⟩ := l185.load (j:=186) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok185 (e.readAligned _ _ ok185) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p185_2)) value185 write_x1 rfl (by decide) rfl
  have r185 : Recorded c (event c.base 185 (some (c.frame+8,8))) m185 m186 := by
    apply h185.recorded
    change event c.base 185 ((m185.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p185_2]; rfl
  have p186_2 : m186.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m186,m185,m184,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p186_1 : m186.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m186,m185,m184,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p186_10 : m186.regs.get? .x10 = some 0#64 := by
    simp (disch := decide) only [m186,m185,m184,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 186 m186).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p186_2
  have ex := execute_stack_adjust (prepared c.base 186 m186) c.frame 256#12 stack
  have eq : c.frame + (256#12).signExtend 64 = c.stack := by
    change c.stack - 256 + 256 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 186 m186 .x2 c.stack
  obtain ⟨step186,l'⟩ := l186.writeReg (j:=187) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 186) m186 w := step186.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p186_1]
  have prep : Stable p s (prepared c.base 187 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 187 w) c.caller (sequentialTarget c.base 187)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 187) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r184 (r185 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,h.frame,rfl⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p186_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p186_10]

end Libp2p.MplexFrame.RISCV64
