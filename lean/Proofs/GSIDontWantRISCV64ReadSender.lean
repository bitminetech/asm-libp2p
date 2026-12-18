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
theorem readSender (e : Boundary c p s) (l12 : Live c p s t 12) (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some count) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (st : Delta p c.rest (spills c p s) t) :
    ∃ u, Segment c.base c.caller t (senderPath c) u ∧ Live c p s u (if cur = c.q.sender then 47 else 14) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some count ∧ u.regs.get? .x13 = some cur ∧ u.regs.get? .x14 = some cell := by
  let m12 := t
  have ptr12 : m12.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have ok12 : c.readable (c.request+8) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  have read12 : loadWord p m12 (c.request+8) = c.q.sender := by
    exact (requestAt e (ownedChange e st) 8 (by decide)).trans e.fields.2.2.2.2.2.1
  let m13 := advanceRegister c.base 12 m12 .x15 (c.q.sender)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.request) (a:=c.request+8) (word:=c.q.sender) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ok12 (alignRead e ok12) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr12))
    read12 put15 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.request+8,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr12]; rfl
  have bl : m13.regs.get? .x13 = some (cur) := by
    simp (disch := decide) only [m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have br : m13.regs.get? .x15 = some (c.q.sender) := by
    simp (disch := decide) only [m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  let m14 := go c.base 13 47 m13 (cur = c.q.sender)
  obtain ⟨h13,l14⟩ := l13.choose (j:=47) (k:=14) e rfl (cur = c.q.sender) (branch13 e l13 bl br)
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  refine ⟨m14,r12 (r13 (.done _)),l14,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
