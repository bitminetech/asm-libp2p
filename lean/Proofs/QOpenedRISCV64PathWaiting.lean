import Proofs.QOpenedRISCV64Ranges
noncomputable section
namespace Libp2p.QOpened.RISCV64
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

open SeenFind (AtByte)

variable {m n h : Machine}


theorem stepWaiting (e : Boundary c p s) (nz : localSlot c.q ≠ 0) (val : loadWord p h (c.state+localSlot c.q+16) = c.q.existing) (l18 : Live c p s t 18) (mem : t.mem = h.mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k14 : t.regs.get? .x14 = some (localSlot c.q)) :
    ∃ u, Segment c.base c.caller t (waitingPath c) u ∧ Live c p s u (if c.q.existing ≠ 0#64 then 65 else 22) ∧
      u.mem = h.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x14 = some (c.state+localSlot c.q) := by
  let m18 := t
  have ptr18 : m18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  have ok18 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read18 : loadWord p m18 (c.frame+16) = c.state := by
    exact keep16 e (t:=m18) (st.same rfl)
  let m19 := advanceRegister c.base 18 m18 .x10 (c.state)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok18 (alignRead e ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put10 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+16,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr18]; rfl
  have lhs19 : m19.regs.get? .x14 = some (localSlot c.q) := by
    simp (disch := decide) only [m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  have rhs19 : m19.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  have ex19 := Observed.RISCV64.execute_add (prepared c.base 19 m19) _ (.Regidx 10) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs19)) (reg10 _ _ ((prepare_read (by decide)).trans rhs19)) (put14 _ _)
  rw [show (localSlot c.q) + (c.state) = c.state+localSlot c.q from BitVec.add_comm _ _] at ex19
  let m20 := advanceRegister c.base 19 m19 .x14 (c.state+localSlot c.q)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x14 (c.state+localSlot c.q) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have ptr20 : m20.regs.get? .x14 = some (c.state+localSlot c.q) := by
    simp (disch := decide) only [m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  have ok20 : c.readable (c.state+localSlot c.q+16) 8 := ⟨rfl,.inl (dataWrite20 e nz)⟩
  have read20 : loadWord p m20 (c.state+localSlot c.q+16) = c.q.existing := by
    rw [sameRead p (show m20.mem = (h).mem from mem)]
    exact val
  let m21 := advanceRegister c.base 20 m20 .x13 (c.q.existing)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.state+localSlot c.q) (a:=c.state+localSlot c.q+16) (word:=c.q.existing) e
    (.Regidx 14) (.Regidx 13) 16 .x13 id rfl ok20 (alignRead e ok20) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr20))
    read20 put13 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.state+localSlot c.q+16,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x14).map (fun y => (y + (16#64),8))) = _
    rw [ptr20]; rfl
  have bl : m21.regs.get? .x13 = some (c.q.existing) := by
    simp (disch := decide) only [m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  let m22 := go c.base 21 65 m21 (c.q.existing ≠ 0#64)
  obtain ⟨h21,l22⟩ := l21.choose (j:=65) (k:=22) e rfl (c.q.existing ≠ 0#64) (branch21 e l21 bl)
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  refine ⟨m22,r18 (r19 (r20 (r21 (.done _)))),l22,(go_mem _ 21 65 m21 (c.q.existing ≠ 0#64)).trans mem,?_,?_,?_⟩
  · simp (disch := decide) only [m22,m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m22,m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m22,m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
