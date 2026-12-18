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
theorem readMember (e : Boundary c p s) (l26 : Live c p s t 26) (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some count) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (h : RowAt c p s cur cell x n m) (fl : t.regs.get? .x17 = some x.packet.push.flags) :
    ∃ u, Segment c.base c.caller t (memberPath c cell) u ∧ Live c p s u (if sub x ≠ 3 then 47 else 31) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some count ∧ u.regs.get? .x13 = some cur ∧ u.regs.get? .x14 = some cell ∧ u.regs.get? .x17 = some x.packet.push.flags ∧ u.regs.get? .x16 = some x.membership := by
  let m26 := t
  have lhs26 : m26.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  have rhs26 : m26.regs.get? .x14 = some (cell) := by
    simp (disch := decide) only [m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  have ex26 := Observed.RISCV64.execute_add (prepared c.base 26 m26) _ (.Regidx 14) (.Regidx 10) (.Regidx 16) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs26)) (reg14 _ _ ((prepare_read (by decide)).trans rhs26)) (put16 _ _)
  let m27 := advanceRegister c.base 26 m26 .x16 (c.state + cell)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x16 (c.state + cell) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have ptr27 : m27.regs.get? .x16 = some (c.state+cell) := by
    simp (disch := decide) only [m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  have ok27 : c.readable (c.state+cell) 8 := h.memberR
  have read27 : loadWord p m27 (c.state+cell) = x.membership := by
    exact (congrFun (sameRead p (show m27.mem = m.mem from mem)) _).trans h.fields.2.2.2
  let m28 := advanceRegister c.base 27 m27 .x16 (x.membership)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.state+cell) (a:=c.state+cell) (word:=x.membership) e
    (.Regidx 16) (.Regidx 16) 0 .x16 id rfl ok27 (alignRead e ok27) (BitVec.add_zero _)
    (reg16 _ _ ((prepare_read (by decide)).trans ptr27))
    read27 put16 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.state+cell,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x16).map (fun y => (y + (0#64),8))) = _
    rw [ptr27]; simp
  have src28 : m28.regs.get? .x16 = some (x.membership) := by
    simp (disch := decide) only [m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  have ex28 := ShellSize.RISCV64.execute_andi (prepared c.base 28 m28) _ (.Regidx 16) (.Regidx 15) 3 _
    (reg16 _ _ ((prepare_read (by decide)).trans src28)) (put15 _ _)
  let m29 := advanceRegister c.base 28 m28 .x15 (x.membership &&& 3)
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x15 (x.membership &&& 3) rfl (by decide) rfl ex28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have ex29 := Observed.RISCV64.execute_addi (prepared c.base 29 m29) _ (.Regidx 0) (.Regidx 5) 3 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 29 m29) = .ok 0#64 _ from rfl) (put5 _ _)
  let m30 := advanceRegister c.base 29 m29 .x5 (3#64)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x5 (3#64) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have bl : m30.regs.get? .x15 = some (sub x) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  have br : m30.regs.get? .x5 = some (3#64) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  let m31 := go c.base 30 47 m30 (sub x ≠ 3#64)
  obtain ⟨h30,l31⟩ := l30.choose (j:=47) (k:=31) e rfl (sub x ≠ 3#64) (branch30 e l30 bl br)
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  refine ⟨m31,r26 (r27 (r28 (r29 (r30 (.done _))))),l31,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,sub,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
