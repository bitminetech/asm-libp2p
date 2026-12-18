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
theorem readStream (e : Boundary c p s) (l23 : Live c p s t 23) (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some count) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (h : RowAt c p s cur cell x n m) (addr : t.regs.get? .x16 = some (c.state+cur)) (fl : t.regs.get? .x17 = some x.packet.push.flags) :
    ∃ u, Segment c.base c.caller t (streamPath c cur) u ∧ Live c p s u (if x.packet.push.outbound = -1 then 47 else 26) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some count ∧ u.regs.get? .x13 = some cur ∧ u.regs.get? .x14 = some cell ∧ u.regs.get? .x17 = some x.packet.push.flags := by
  let m23 := t
  have ptr23 : m23.regs.get? .x16 = some (c.state+cur) := by
    simp (disch := decide) only [m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,fl,BitVec.add_zero] <;> rfl
  have ok23 : c.readable (c.state+cur+80) 8 := h.streamR
  have read23 : loadWord p m23 (c.state+cur+80) = x.packet.push.outbound := by
    exact (congrFun (sameRead p (show m23.mem = m.mem from mem)) _).trans h.fields.2.2.1
  let m24 := advanceRegister c.base 23 m23 .x15 (x.packet.push.outbound)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=c.state+cur) (a:=c.state+cur+80) (word:=x.packet.push.outbound) e
    (.Regidx 16) (.Regidx 15) 80 .x15 id rfl ok23 (alignRead e ok23) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr23))
    read23 put15 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.state+cur+80,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x16).map (fun y => (y + (80#64),8))) = _
    rw [ptr23]; rfl
  have src24 : m24.regs.get? .x15 = some (x.packet.push.outbound) := by
    simp (disch := decide) only [m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,fl,BitVec.add_zero] <;> rfl
  have ex24 := Observed.RISCV64.execute_addi (prepared c.base 24 m24) _ (.Regidx 15) (.Regidx 15) 1 _
    (reg15 _ _ ((prepare_read (by decide)).trans src24)) (put15 _ _)
  let m25 := advanceRegister c.base 24 m24 .x15 (x.packet.push.outbound+1)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x15 (x.packet.push.outbound+1) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have bl : m25.regs.get? .x15 = some (x.packet.push.outbound+1) := by
    simp (disch := decide) only [m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,fl,BitVec.add_zero] <;> rfl
  let m26 := go c.base 25 47 m25 (x.packet.push.outbound+1 = 0#64)
  obtain ⟨h25,l26⟩ := l25.choose (j:=47) (k:=26) e rfl (x.packet.push.outbound+1 = 0#64) (branch25 e l25 bl)
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have same : (if x.packet.push.outbound+1 = 0#64 then (47 : Fin 56) else 26) = (if x.packet.push.outbound = -1 then 47 else 26) := by
    have h : x.packet.push.outbound + 1 = 0#64 ↔ x.packet.push.outbound = -1 := GsReady.sentinel _
    simp only [h]
  rw [same] at l26
  refine ⟨m26,r23 (r24 (r25 (.done _))),l26,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,fl,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,fl,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,fl,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,fl,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,fl,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,fl,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,fl,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
