import Proofs.CheckEventRISCV64Ready
import Requirements.CheckEventRISCV64ABI

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {x : Machine} {v : Word}

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
open MplexHeader.RISCV64 (execute_stack_adjust execute_saved_return)

theorem restore (e : Boundary c p s) (fr : Frame c p s x) (h : Ready c p s x t v) :
    ∃ u, Segment c.base c.caller t (cleanupEvents c) u ∧ ABI c p s u ∧ u.regs.get? .x10 = some (v) ∧ Same c p s u := by
  obtain ⟨l284,sp,result,same,mem⟩ := h
  let m284 := t
  have p284_2 := sp
  have ok284 : c.access (c.frame+8) 8 := .inl ⟨rfl,.inl rfl⟩
  have value284 : loadWord p m284 (c.frame+8) = c.caller := by
    unfold Frame loadWord Placement.view at fr
    simp only [m284,loadWord,Placement.view,mem];exact fr
  let m285 := advanceRegister c.base 284 m284 .x1 (c.caller)
  obtain ⟨h284,l285⟩ := l284.load (j:=285) (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 8 .x1 id rfl ok284 (e.readAligned _ _ ok284) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p284_2)) value284 write_x1 rfl (by decide) rfl
  have r284 : Recorded c (event c.base 284 (some (c.frame+8,8))) m284 m285 := by
    apply h284.recorded
    change event c.base 284 ((m284.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p284_2]; rfl
  have p285_2 : m285.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m285,m284,result,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p285_1 : m285.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m285,m284,result,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p285_10 : m285.regs.get? .x10 = some v := by
    simp (disch := decide) only [m285,m284,result,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 285 m285).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p285_2
  have ex := execute_stack_adjust (prepared c.base 285 m285) c.frame 16#12 stack
  have eq : c.frame + (16#12).signExtend 64 = c.stack := by
    change c.stack - 16 + 16 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 285 m285 .x2 c.stack
  obtain ⟨step285,l'⟩ := l285.writeReg (j:=286) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 285) m285 w := step285.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p285_1]
  have prep : Stable p s (prepared c.base 286 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 286 w) c.caller (sequentialTarget c.base 286)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 286) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r284 (r (last (.done _))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,same⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p285_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p285_10]


end Libp2p.CheckEvent.RISCV64
