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


theorem stepTransport (e : Boundary c p s) (nz : localSlot c.q ≠ 0) (owner : loadWord p h (c.state+localSlot c.q+8) = word c.q.owner)
    (table : loadWord p h (c.state+1296) = word c.q.lookup.geometry.start)
    (flags : loadWord p h (c.state+ownerOffset c.q+8) = c.q.flags) (l22 : Live c p s t 22) (mem : t.mem = h.mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k14 : t.regs.get? .x14 = some (c.state+localSlot c.q)) :
    ∃ u, Segment c.base c.caller t (transportPath c) u ∧ Live c p s u (if c.q.flags &&& 1024#64 = 0#64 then 65 else 31) ∧
      u.mem = h.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x14 = some (c.state+ownerOffset c.q) := by
  let m22 := t
  have ptr22 : m22.regs.get? .x14 = some (c.state+localSlot c.q) := by
    simp (disch := decide) only [m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ok22 : c.readable (c.state+localSlot c.q+8) 8 := ⟨rfl,.inl (dataWrite22 e nz)⟩
  have read22 : loadWord p m22 (c.state+localSlot c.q+8) = word c.q.owner := by
    rw [sameRead p (show m22.mem = (h).mem from mem)]
    exact owner
  let m23 := advanceRegister c.base 22 m22 .x15 (word c.q.owner)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.state+localSlot c.q) (a:=c.state+localSlot c.q+8) (word:=word c.q.owner) e
    (.Regidx 14) (.Regidx 15) 8 .x15 id rfl ok22 (alignRead e ok22) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr22))
    read22 put15 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.state+localSlot c.q+8,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x14).map (fun y => (y + (8#64),8))) = _
    rw [ptr22]; rfl
  have ex23 := Observed.RISCV64.execute_addi (prepared c.base 23 m23) _ (.Regidx 0) (.Regidx 16) 1680 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 23 m23) = .ok 0#64 _ from rfl) (put16 _ _)
  let m24 := advanceRegister c.base 23 m23 .x16 (1680#64)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x16 (1680#64) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have lhs24 : m24.regs.get? .x15 = some (word c.q.owner) := by
    simp (disch := decide) only [m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have rhs24 : m24.regs.get? .x16 = some (1680#64) := by
    simp (disch := decide) only [m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ex24 := ShellSize.RISCV64.execute_multiply (prepared c.base 24 m24) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs24)) (reg16 _ _ ((prepare_read (by decide)).trans rhs24)) (put15 _ _)
  let m25 := advanceRegister c.base 24 m24 .x15 (word c.q.owner * 1680#64)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x15 (word c.q.owner * 1680#64) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have ptr25 : m25.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ok25 : c.readable (c.state+1296) 8 := ⟨rfl,.inl (baseWrite e 1296 (by decide) (by decide))⟩
  have read25 : loadWord p m25 (c.state+1296) = word c.q.lookup.geometry.start := by
    rw [sameRead p (show m25.mem = (h).mem from mem)]
    exact table
  let m26 := advanceRegister c.base 25 m25 .x14 (word c.q.lookup.geometry.start)
  obtain ⟨h25,l26⟩ := l25.load (j:=26) (ptr:=c.state) (a:=c.state+1296) (word:=word c.q.lookup.geometry.start) e
    (.Regidx 10) (.Regidx 14) 1296 .x14 id rfl ok25 (alignRead e ok25) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr25))
    read25 put14 rfl (by decide) rfl
  have r25 : Recorded c (event c.base 25 (some (c.state+1296,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x10).map (fun y => (y + (1296#64),8))) = _
    rw [ptr25]; rfl
  have lhs26 : m26.regs.get? .x14 = some (word c.q.lookup.geometry.start) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have rhs26 : m26.regs.get? .x15 = some (word c.q.owner * 1680#64) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ex26 := Observed.RISCV64.execute_add (prepared c.base 26 m26) _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs26)) (reg15 _ _ ((prepare_read (by decide)).trans rhs26)) (put14 _ _)
  rw [show word c.q.lookup.geometry.start + word c.q.owner * 1680#64 = ownerOffset c.q by simp [ownerOffset,word,BitVec.ofNat_add,BitVec.ofNat_mul]] at ex26
  let m27 := advanceRegister c.base 26 m26 .x14 (ownerOffset c.q)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x14 (ownerOffset c.q) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have lhs27 : m27.regs.get? .x14 = some (ownerOffset c.q) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have rhs27 : m27.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ex27 := Observed.RISCV64.execute_add (prepared c.base 27 m27) _ (.Regidx 10) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs27)) (reg10 _ _ ((prepare_read (by decide)).trans rhs27)) (put14 _ _)
  rw [show (ownerOffset c.q) + (c.state) = c.state+ownerOffset c.q from BitVec.add_comm _ _] at ex27
  let m28 := advanceRegister c.base 27 m27 .x14 (c.state+ownerOffset c.q)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x14 (c.state+ownerOffset c.q) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have ptr28 : m28.regs.get? .x14 = some (c.state+ownerOffset c.q) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ok28 : c.readable (c.state+ownerOffset c.q+8) 8 := ⟨rfl,.inl (dataWrite28 e nz)⟩
  have read28 : loadWord p m28 (c.state+ownerOffset c.q+8) = c.q.flags := by
    rw [sameRead p (show m28.mem = (h).mem from mem)]
    exact flags
  let m29 := advanceRegister c.base 28 m28 .x15 (c.q.flags)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.state+ownerOffset c.q) (a:=c.state+ownerOffset c.q+8) (word:=c.q.flags) e
    (.Regidx 14) (.Regidx 15) 8 .x15 id rfl ok28 (alignRead e ok28) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put15 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.state+ownerOffset c.q+8,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x14).map (fun y => (y + (8#64),8))) = _
    rw [ptr28]; rfl
  have src29 : m29.regs.get? .x15 = some (c.q.flags) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ex29 := ShellSize.RISCV64.execute_andi (prepared c.base 29 m29) _ (.Regidx 15) (.Regidx 15) 1024 _
    (reg15 _ _ ((prepare_read (by decide)).trans src29)) (put15 _ _)
  let m30 := advanceRegister c.base 29 m29 .x15 (c.q.flags &&& 1024)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x15 (c.q.flags &&& 1024) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have bl : m30.regs.get? .x15 = some (c.q.flags &&& 1024#64) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  let m31 := go c.base 30 65 m30 (c.q.flags &&& 1024#64 = 0#64)
  obtain ⟨h30,l31⟩ := l30.choose (j:=65) (k:=31) e rfl (c.q.flags &&& 1024#64 = 0#64) (branch30 e l30 bl)
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  refine ⟨m31,r22 (r23 (r24 (r25 (r26 (r27 (r28 (r29 (r30 (.done _))))))))),l31,(go_mem _ 30 65 m30 (c.q.flags &&& 1024#64 = 0#64)).trans mem,?_,?_,?_⟩
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
