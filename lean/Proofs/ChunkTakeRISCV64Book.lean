import Proofs.ChunkTakeRISCV64Held
import Proofs.ChunkTakeRISCV64State
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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



theorem commit (e : Boundary c p s) (h : DoneCopy c p s t) :
    ∃ u, Segment c.base c.caller t (commitHead c) u ∧ Booked c p s u (if complete c.q then 33 else 31) := by
  let m22 := t
  obtain ⟨l22,st,arg,sp,ch,len,sent,total,mem⟩ := h

  have slot : loadWord p t (c.input+16) = word c.q.slot := by
    rw [sameRead p mem]
    exact (requestWord e ((copiedDelta e).widen workOwned) (.inr (.inl rfl))).trans e.inputs.slot
  have queued : loadWord p t (stream c.state c.q+104) = c.q.queued := by
    rw [sameRead p mem]
    exact (workWord e (copiedDelta e) (.inr (streamCell e.valid _ 104 (by decide) (by decide)))).trans e.inputs.queued
  have p22 : m22.regs.get? .x11 = some (c.input) := arg
  have ok22 : c.readable (c.input+16) 8 := ⟨rfl,(.inr (.inr (.inl rfl)))⟩
  let m23 := advanceRegister c.base 22 m22 .x12 (word c.q.slot)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.input) (a:=c.input+16) (word:=word c.q.slot) e
    (.Regidx 11) (.Regidx 12) 16 .x12 id rfl ok22 (alignRead e ok22) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p22)) slot put12 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.input+16,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map (fun x => (x + (16#64),8))) = _
    rw [p22]; rfl
  have v23 : m23.regs.get? .x12 = some (word c.q.slot) := advance_known _ _ _ _ _ (by decide)
  have state23 : m23.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m23,go_other,proceeded,redirected,advance_other,store_other,advance_known,m22,st]
  have add23 := Observed.RISCV64.execute_add (prepared c.base 23 m23) _
    (.Regidx 12) (.Regidx 10) (.Regidx 12) (c.state) (word c.q.slot)
    (reg10 _ _ ((prepare_read (by decide)).trans state23))
    (reg12 _ _ ((prepare_read (by decide)).trans v23)) (put12 _ _)
  let m24 := advanceRegister c.base 23 m23 .x12 (stream c.state c.q)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x12 (stream c.state c.q) rfl (by decide) rfl add23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have p24 : m24.regs.get? .x12 = some (stream c.state c.q) := by
    simp (disch := decide) only [m24,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have ok24 : c.readable (stream c.state c.q+104) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (streamCell e.valid _ 104 (by decide) (by decide))))))⟩
  let m25 := advanceRegister c.base 24 m24 .x13 (c.q.queued)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=stream c.state c.q) (a:=stream c.state c.q+104) (word:=c.q.queued) e
    (.Regidx 12) (.Regidx 13) 104 .x13 id rfl ok24 (alignRead e ok24) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p24)) queued put13 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (stream c.state c.q+104,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x12).map (fun x => (x + (104#64),8))) = _
    rw [p24]; rfl
  have v25 : m25.regs.get? .x13 = some (c.q.queued) := advance_known _ _ _ _ _ (by decide)
  have n25 : m25.regs.get? .x17 = some (count c.q) := by
    simp (disch := decide) only [m25,m24,m23,go_other,proceeded,redirected,advance_other,store_other,advance_known,m22,total]
  have add25 := Observed.RISCV64.execute_sub (prepared c.base 25 m25) _
    (.Regidx 17) (.Regidx 13) (.Regidx 13) (c.q.queued) (count c.q)
    (reg13 _ _ ((prepare_read (by decide)).trans v25))
    (reg17 _ _ ((prepare_read (by decide)).trans n25)) (put13 _ _)
  let m26 := advanceRegister c.base 25 m25 .x13 (c.q.queued-count c.q)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x13 (c.q.queued-count c.q) rfl (by decide) rfl add25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have v26 : m26.regs.get? .x16 = some (c.q.sent) := by
    simp (disch := decide) only [m26,m25,m24,m23,go_other,proceeded,redirected,advance_other,store_other,advance_known,m22,sent]
  have n26 : m26.regs.get? .x17 = some (count c.q) := by
    simp (disch := decide) only [m26,m25,m24,m23,go_other,proceeded,redirected,advance_other,store_other,advance_known,m22,total]
  have add26 := Observed.RISCV64.execute_add (prepared c.base 26 m26) _
    (.Regidx 17) (.Regidx 16) (.Regidx 16) (c.q.sent) (count c.q)
    (reg16 _ _ ((prepare_read (by decide)).trans v26))
    (reg17 _ _ ((prepare_read (by decide)).trans n26)) (put16 _ _)
  let m27 := advanceRegister c.base 26 m26 .x16 (c.q.sent+count c.q)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x16 (c.q.sent+count c.q) rfl (by decide) rfl add26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have v27 : m27.regs.get? .x17 = some (count c.q) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,go_other,proceeded,redirected,advance_other,store_other,advance_known,m22,total]
  have p27 : m27.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,go_other,proceeded,redirected,advance_other,store_other,advance_known,m22,arg]
  have ok27 : c.writable (c.input+8) := (.inr (.inl rfl))
  let m28 := storeAdvanced p c.base 27 m27 (c.input+8) (count c.q)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (ptr:=c.input) (a:=c.input+8) (word:=count c.q) e
    (.Regidx 17) (.Regidx 11) 8 rfl ok27 (alignWrite e ok27) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p27))
    (reg17 _ _ ((prepare_read (by decide)).trans v27)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.input+8,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [p27]; rfl
  have v28 : m28.regs.get? .x16 = some (c.q.sent+count c.q) := by
    simp (disch := decide) only [m28,m27,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have p28 : m28.regs.get? .x14 = some (chunk c.state c.q) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,go_other,proceeded,redirected,advance_other,store_other,advance_known,m22,ch]
  have ok28 : c.writable (chunk c.state c.q+16) := (.inr (.inr (chunkCell e.valid _ 16 (by decide) (by decide))))
  let m29 := storeAdvanced p c.base 28 m28 (chunk c.state c.q+16) (c.q.sent+count c.q)
  obtain ⟨h28,l29⟩ := l28.store (j:=29) (ptr:=chunk c.state c.q) (a:=chunk c.state c.q+16) (word:=c.q.sent+count c.q) e
    (.Regidx 16) (.Regidx 14) 16 rfl ok28 (alignWrite e ok28) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p28))
    (reg16 _ _ ((prepare_read (by decide)).trans v28)) rfl
  have r28 : Recorded c (event c.base 28 (some (chunk c.state c.q+16,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x14).map (fun x => (x + 16#64,8))) = _
    rw [p28]; rfl
  have v29 : m29.regs.get? .x13 = some (c.q.queued-count c.q) := by
    simp (disch := decide) only [m29,m28,m27,m26,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have p29 : m29.regs.get? .x12 = some (stream c.state c.q) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have ok29 : c.writable (stream c.state c.q+104) := (.inr (.inr (streamCell e.valid _ 104 (by decide) (by decide))))
  let m30 := storeAdvanced p c.base 29 m29 (stream c.state c.q+104) (c.q.queued-count c.q)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (ptr:=stream c.state c.q) (a:=stream c.state c.q+104) (word:=c.q.queued-count c.q) e
    (.Regidx 13) (.Regidx 12) 104 rfl ok29 (alignWrite e ok29) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p29))
    (reg13 _ _ ((prepare_read (by decide)).trans v29)) rfl
  have r29 : Recorded c (event c.base 29 (some (stream c.state c.q+104,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x12).map (fun x => (x + 104#64,8))) = _
    rw [p29]; rfl
  have v30 : m30.regs.get? .x16 = some (c.q.sent+count c.q) := by
    simp (disch := decide) only [m30,m29,m28,m27,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have len30 : m30.regs.get? .x15 = some (c.q.length) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,go_other,proceeded,redirected,advance_other,store_other,advance_known,m22,len]
  let m31 := go c.base 30 33 m30 (c.q.sent+count c.q = c.q.length)
  obtain ⟨h30,l31⟩ := l30.choose (j:=33) (k:=31) e rfl (c.q.sent+count c.q = c.q.length)
    (branch30 e l30 v30 len30)
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl

  have ma := storeEq mem (c.input+8) (count c.q) p
  have mb := storeEq ma (chunk c.state c.q+16) (c.q.sent+count c.q) p
  have mc := storeEq mb (stream c.state c.q+104) (c.q.queued-count c.q) p
  have mu : m31.mem = (updated c p s).mem := by
    rw [show m31.mem = m30.mem from go_mem _ _ _ _ _]
    simp only [updated,advance]
    exact mc
  refine ⟨m31,r22 ( r23 ( r24 ( r25 ( r26 ( r27 ( r28 ( r29 ( r30 ( .done _))))))))),⟨l31,?_, ?_, ?_, ?_, ?_, ?_, ?_, mu⟩⟩
  all_goals simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,go_other,proceeded,redirected,advance_other,store_other,advance_known,m22,st,arg,sp,ch,len]

end Libp2p.ChunkTake.RISCV64
