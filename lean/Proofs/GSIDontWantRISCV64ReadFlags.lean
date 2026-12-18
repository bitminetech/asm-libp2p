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
theorem readFlags (e : Boundary c p s) (l19 : Live c p s t 19) (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some count) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (h : RowAt c p s cur cell x n m) (addr : t.regs.get? .x16 = some (c.state+cur)) :
    ∃ u, Segment c.base c.caller t (flagsPath c cur) u ∧ Live c p s u (if caps x ≠ 10 then 47 else 23) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some count ∧ u.regs.get? .x13 = some cur ∧ u.regs.get? .x14 = some cell ∧ u.regs.get? .x16 = some (c.state+cur) ∧ u.regs.get? .x17 = some x.packet.push.flags := by
  let m19 := t
  have ptr19 : m19.regs.get? .x16 = some (c.state+cur) := by
    simp (disch := decide) only [m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  have ok19 : c.readable (c.state+cur+72) 8 := h.flagsR
  have read19 : loadWord p m19 (c.state+cur+72) = x.packet.push.flags := by
    exact (congrFun (sameRead p (show m19.mem = m.mem from mem)) _).trans h.fields.2.1
  let m20 := advanceRegister c.base 19 m19 .x17 (x.packet.push.flags)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.state+cur) (a:=c.state+cur+72) (word:=x.packet.push.flags) e
    (.Regidx 16) (.Regidx 17) 72 .x17 id rfl ok19 (alignRead e ok19) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr19))
    read19 put17 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.state+cur+72,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x16).map (fun y => (y + (72#64),8))) = _
    rw [ptr19]; rfl
  have src20 : m20.regs.get? .x17 = some (x.packet.push.flags) := by
    simp (disch := decide) only [m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  have ex20 := ShellSize.RISCV64.execute_andi (prepared c.base 20 m20) _ (.Regidx 17) (.Regidx 15) 10 _
    (reg17 _ _ ((prepare_read (by decide)).trans src20)) (put15 _ _)
  let m21 := advanceRegister c.base 20 m20 .x15 (x.packet.push.flags &&& 10)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x15 (x.packet.push.flags &&& 10) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have ex21 := Observed.RISCV64.execute_addi (prepared c.base 21 m21) _ (.Regidx 0) (.Regidx 5) 10 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 21 m21) = .ok 0#64 _ from rfl) (put5 _ _)
  let m22 := advanceRegister c.base 21 m21 .x5 (10#64)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x5 (10#64) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have bl : m22.regs.get? .x15 = some (caps x) := by
    simp (disch := decide) only [m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  have br : m22.regs.get? .x5 = some (10#64) := by
    simp (disch := decide) only [m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  let m23 := go c.base 22 47 m22 (caps x ≠ 10#64)
  obtain ⟨h22,l23⟩ := l22.choose (j:=47) (k:=23) e rfl (caps x ≠ 10#64) (branch22 e l22 bl br)
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  refine ⟨m23,r19 (r20 (r21 (r22 (.done _)))),l23,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,addr,caps,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
