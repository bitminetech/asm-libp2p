import Proofs.GSIDontWantRISCV64Ready
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


variable {cur cell count : Word} {x : Entry} {m : Machine} {n : Nat}
theorem readTest (e : Boundary c p s) (l11 : Live c p s t 11) (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some count) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) :
    ∃ u, Segment c.base c.caller t (testPath c) u ∧ Live c p s u (if count = 0#64 then 52 else 12) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some count ∧ u.regs.get? .x13 = some cur ∧ u.regs.get? .x14 = some cell := by
  let m11 := t
  have bl : m11.regs.get? .x12 = some (count) := by
    simp (disch := decide) only [m11,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  let m12 := go c.base 11 52 m11 (count = 0#64)
  obtain ⟨h11,l12⟩ := l11.choose (j:=52) (k:=12) e rfl (count = 0#64) (branch11 e l11 bl)
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  refine ⟨m12,r11 (.done _),l12,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m12,m11,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
