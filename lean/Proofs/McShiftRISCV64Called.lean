import Proofs.McShiftRISCV64Timed
noncomputable section
namespace Libp2p.McShift.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



variable {m : Machine} {x : Row} {xs : List Row}

structure Arguments (c : Call) (p : Mapping) (s u m : Machine) (x : Row) : Prop where
  stable : Stable p s u
  pc : u.regs.get? .PC = some (c.base-35504)
  link : u.regs.get? .x1 = some (c.base+124)
  sp : u.regs.get? .x2 = some c.frame
  state : u.regs.get? .x10 = some c.state
  input : u.regs.get? .x11 = some c.input
  mem : u.mem = (prepare (storeWord p) c.input c.q.cfg x m).mem

theorem called (e : Boundary c p s) (h : Ready c p s t 22 m)
    (args : Params c x t) (member : x ∈ c.q.rows)
    (payload : loadWord p m (c.state+offset c.q.cfg x+48) = x.heap.offset) :
    ∃ u, Segment c.base c.caller t (invoke c x) u ∧ Arguments c p s u m x := by
  obtain ⟨l22,sp,mem⟩ := h
  obtain ⟨state,addr,cap,idx,stride,pos⟩ := args
  let m22 := t
  have ptr22 : m22.regs.get? .x14 = some (c.state+offset c.q.cfg x) := by
    simp (disch := decide) only [m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have ok22 : c.readable (c.state+offset c.q.cfg x+48) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨x,member,.inr rfl⟩))))))))⟩
  have read22 : loadWord p m22 (c.state+offset c.q.cfg x+48) = x.heap.offset := by
    have same : m22.mem = m.mem := mem
    rw [sameRead p same]
    exact payload
  let m23 := advanceRegister c.base 22 m22 .x17 (x.heap.offset)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.state+offset c.q.cfg x) (a:=c.state+offset c.q.cfg x+48) (word:=x.heap.offset) e
    (.Regidx 14) (.Regidx 17) 48 .x17 id rfl ok22 (alignRead e ok22) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr22)) read22 put17 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.state+offset c.q.cfg x+48,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x14).map (fun y => (y + (48#64),8))) = _
    rw [ptr22]; rfl
  have src23_1 : m23.regs.get? .x16 = some (word c.q.cfg.capacity) := by
    simp (disch := decide) only [m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have read23_1 := reg16 (prepared c.base 23 m23) _ ((prepare_read (by decide)).trans src23_1)
  have src23_2 : m23.regs.get? .x16 = some (word c.q.cfg.capacity) := by
    simp (disch := decide) only [m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have read23_2 := reg16 (prepared c.base 23 m23) _ ((prepare_read (by decide)).trans src23_2)
  have ex23 := ShellSize.RISCV64.execute_add (prepared c.base 23 m23)
    (.Regidx 16) (.Regidx 16) (.Regidx 16) (word c.q.cfg.capacity) (word c.q.cfg.capacity) (put (prepared c.base 23 m23) .x16 (word c.q.cfg.capacity + word c.q.cfg.capacity)) read23_1 read23_2 rfl
  let m24 := advanceRegister c.base 23 m23 .x16 (word c.q.cfg.capacity + word c.q.cfg.capacity)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x16 (word c.q.cfg.capacity + word c.q.cfg.capacity) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have sp24 : m24.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have val24 : m24.regs.get? .x17 = some (x.heap.offset) := by
    simp (disch := decide) only [m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have ok24 : c.writable (c.frame+24) := .inr (.inr (.inl rfl))
  let m25 := storeAdvanced p c.base 24 m24 (c.frame+24) (x.heap.offset)
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (word:=x.heap.offset) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 17) (.Regidx 2) 24 rfl ok24 (alignWrite e ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp24))
    (reg17 _ _ ((prepare_read (by decide)).trans val24)) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+24,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [sp24]; rfl
  have sp25 : m25.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have val25 : m25.regs.get? .x16 = some (word (2*c.q.cfg.capacity)) := by
    simp (disch := decide) only [m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have ok25 : c.writable (c.frame+32) := .inr (.inr (.inr (.inl rfl)))
  let m26 := storeAdvanced p c.base 25 m25 (c.frame+32) (word (2*c.q.cfg.capacity))
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (word:=word (2*c.q.cfg.capacity)) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 16) (.Regidx 2) 32 rfl ok25 (alignWrite e ok25) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp25))
    (reg16 _ _ ((prepare_read (by decide)).trans val25)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.frame+32,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [sp25]; rfl
  have sp26 : m26.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have val26 : m26.regs.get? .x15 = some (word x.del.target.index) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have ok26 : c.writable (c.frame+40) := .inr (.inr (.inr (.inr (.inl rfl))))
  let m27 := storeAdvanced p c.base 26 m26 (c.frame+40) (word x.del.target.index)
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (word:=word x.del.target.index) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 15) (.Regidx 2) 40 rfl ok26 (alignWrite e ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp26))
    (reg15 _ _ ((prepare_read (by decide)).trans val26)) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+40,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [sp26]; rfl
  have sp27 : m27.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have val27 : m27.regs.get? .x13 = some (word c.q.cfg.stride) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have ok27 : c.writable (c.frame+48) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  let m28 := storeAdvanced p c.base 27 m27 (c.frame+48) (word c.q.cfg.stride)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (word:=word c.q.cfg.stride) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 13) (.Regidx 2) 48 rfl ok27 (alignWrite e ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp27))
    (reg13 _ _ ((prepare_read (by decide)).trans val27)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+48,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [sp27]; rfl
  have sp28 : m28.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have val28 : m28.regs.get? .x12 = some (offset c.q.cfg x) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  have ok28 : c.writable (c.frame+56) := .inr (.inr (.inr (.inr (.inr (.inr (rfl))))))
  let m29 := storeAdvanced p c.base 28 m28 (c.frame+56) (offset c.q.cfg x)
  obtain ⟨h28,l29⟩ := l28.store (j:=29) (word:=offset c.q.cfg x) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 12) (.Regidx 2) 56 rfl ok28 (alignWrite e ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp28))
    (reg12 _ _ ((prepare_read (by decide)).trans val28)) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+56,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [sp28]; rfl

  have sp29 : m29.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  let m30 := advanceRegister c.base 29 m29 .x11 c.input
  have ex29 := Observed.RISCV64.execute_addi (prepared c.base 29 m29)
    (put (prepared c.base 29 m29) .x11 c.input) (.Regidx 2) (.Regidx 11) 24 c.frame
    (read_x2 _ _ ((prepare_read (by decide)).trans sp29)) rfl
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x11 c.input rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  obtain ⟨h30,stable⟩ := transferDrop e l30
  have r30 : Recorded c (event c.base 30) m30 (enterDrop c.base m30) := h30.recorded rfl
  refine ⟨_,r22 (r23 (r24 (r25 (r26 (r27 (r28 (r29 (r30 (.done _))))))))),stable,read_put _ _ _,?_,?_,?_,?_,?_⟩
  · rw [enterDrop,read_put_other _ _ _ _ (by decide),read_put,linkDrop]
  · simp (disch := decide) only [enterDrop_other,m30,m29,m28,m27,m26,m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  · simp (disch := decide) only [enterDrop_other,m30,m29,m28,m27,m26,m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  · simp (disch := decide) only [enterDrop_other,m30,m29,m28,m27,m26,m25,m24,m23,m22,go_other,advance_other,advance_known,sp,store_other,state,addr,cap,idx,stride,pos,twice]
  · simp [prepare,Call.input,BitVec.add_assoc]
    have e24 : m24.mem = m.mem := mem
    have e25 := storeEq e24 (c.frame+24) (x.heap.offset) p
    have e26 := storeEq e25 (c.frame+32) (word (2*c.q.cfg.capacity)) p
    have e27 := storeEq e26 (c.frame+40) (word x.del.target.index) p
    have e28 := storeEq e27 (c.frame+48) (word c.q.cfg.stride) p
    have e29 := storeEq e28 (c.frame+56) (offset c.q.cfg x) p
    exact e29

end Libp2p.McShift.RISCV64
