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
theorem readTag (e : Boundary c p s) (l14 : Live c p s t 14) (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some count) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (h : RowAt c p s cur cell x n m) :
    ∃ u, Segment c.base c.caller t (tagPath c cur) u ∧ Live c p s u (if tag x ≠ 1 then 47 else 19) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some count ∧ u.regs.get? .x13 = some cur ∧ u.regs.get? .x14 = some cell ∧ u.regs.get? .x16 = some (c.state+cur) := by
  let m14 := t
  have lhs14 : m14.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  have rhs14 : m14.regs.get? .x13 = some (cur) := by
    simp (disch := decide) only [m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  have ex14 := Observed.RISCV64.execute_add (prepared c.base 14 m14) _ (.Regidx 13) (.Regidx 10) (.Regidx 16) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs14)) (reg13 _ _ ((prepare_read (by decide)).trans rhs14)) (put16 _ _)
  let m15 := advanceRegister c.base 14 m14 .x16 (c.state + cur)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x16 (c.state + cur) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have ptr15 : m15.regs.get? .x16 = some (c.state+cur) := by
    simp (disch := decide) only [m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  have ok15 : c.readable (c.state+cur) 8 := h.tagR
  have read15 : loadWord p m15 (c.state+cur) = x.packet.push.tag := by
    exact (congrFun (sameRead p (show m15.mem = m.mem from mem)) _).trans h.fields.1
  let m16 := advanceRegister c.base 15 m15 .x15 (x.packet.push.tag)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.state+cur) (a:=c.state+cur) (word:=x.packet.push.tag) e
    (.Regidx 16) (.Regidx 15) 0 .x15 id rfl ok15 (alignRead e ok15) (BitVec.add_zero _)
    (reg16 _ _ ((prepare_read (by decide)).trans ptr15))
    read15 put15 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.state+cur,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x16).map (fun y => (y + (0#64),8))) = _
    rw [ptr15]; simp
  have src16 : m16.regs.get? .x15 = some (x.packet.push.tag) := by
    simp (disch := decide) only [m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  have ex16 := Slot.RISCV64.execute_srli (prepared c.base 16 m16) _ (.Regidx 15) (.Regidx 15) (x.packet.push.tag)
    (reg15 _ _ ((prepare_read (by decide)).trans src16)) (put15 _ _)
  let m17 := advanceRegister c.base 16 m16 .x15 ((x.packet.push.tag) >>> 32)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x15 ((x.packet.push.tag) >>> 32) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have ex17 := Observed.RISCV64.execute_addi (prepared c.base 17 m17) _ (.Regidx 0) (.Regidx 5) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 17 m17) = .ok 0#64 _ from rfl) (put5 _ _)
  let m18 := advanceRegister c.base 17 m17 .x5 (1#64)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x5 (1#64) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have bl : m18.regs.get? .x15 = some (tag x) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  have br : m18.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  let m19 := go c.base 18 47 m18 (tag x ≠ 1#64)
  obtain ⟨h18,l19⟩ := l18.choose (j:=47) (k:=19) e rfl (tag x ≠ 1#64) (branch18 e l18 bl br)
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  refine ⟨m19,r14 (r15 (r16 (r17 (r18 (.done _))))),l19,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m19,m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,tag,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
