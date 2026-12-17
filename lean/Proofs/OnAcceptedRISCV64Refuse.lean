import Proofs.OnAcceptedRISCV64Action
noncomputable section
namespace Libp2p.OnAccepted.RISCV64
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



theorem sendRefuse (e : Boundary c p s) (l : Live c p s t 24)
    (fit : 24 ≤ room c.q) (mem : t.mem = (allocated c p s).mem)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (24#64))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x17 : t.regs.get? .x17 = some (c.q.token)) :
    ∃ u, SegmentAt c t (refusePath c) u ∧ Live c p s u 68 ∧
      u.mem = (refuse (storeWord p) c.actions c.q (allocated c p s)).mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m24 := t
  have l24 := l
  have ex24 := Observed.RISCV64.execute_addi (prepared c.base 24 m24) _ (.Regidx 0) (.Regidx 6) 3 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 24 m24) = .ok 0#64 _ from rfl) (put6 _ _)
  let m25 := advanceRegister c.base 24 m24 .x6 (3#64)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x6 (3#64) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have ptr25 : m25.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m25,m24,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have val25 : m25.regs.get? .x5 = some (24#64) := by
    simp (disch := decide) only [m25,m24,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  let m26 := storeAdvanced p c.base 25 m25 (c.dest) (24#64)
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (word:=24#64) (ptr:=c.dest) (a:=c.dest) e
    (.Regidx 5) (.Regidx 15) 0 rfl (startW e (by omega)) (alignWrite e (startW e (by omega))) (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans ptr25))
    (reg5 _ _ ((prepare_read (by decide)).trans val25)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.dest,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x15).map (fun y => (y + (0#64),8))) = _
    rw [ptr25]; simp
  have ptr26 : m26.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m26,m25,m24,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have val26 : m26.regs.get? .x6 = some (3#64) := by
    simp (disch := decide) only [m26,m25,m24,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  let m27 := storeAdvanced p c.base 26 m26 (c.dest+8) (3#64)
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (word:=3#64) (ptr:=c.dest) (a:=c.dest+8) e
    (.Regidx 6) (.Regidx 15) 8 rfl (actionW e 8 (by decide) (by omega)) (alignWrite e (actionW e 8 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr26))
    (reg6 _ _ ((prepare_read (by decide)).trans val26)) rfl
  have r26 : Recorded c (event c.base 26 (some (c.dest+8,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x15).map (fun y => (y + (8#64),8))) = _
    rw [ptr26]; rfl
  have ptr27 : m27.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m27,m26,m25,m24,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have val27 : m27.regs.get? .x17 = some (c.q.token) := by
    simp (disch := decide) only [m27,m26,m25,m24,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  let m28 := storeAdvanced p c.base 27 m27 (c.dest+16) (c.q.token)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (word:=c.q.token) (ptr:=c.dest) (a:=c.dest+16) e
    (.Regidx 17) (.Regidx 15) 16 rfl (actionW e 16 (by decide) (by omega)) (alignWrite e (actionW e 16 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr27))
    (reg17 _ _ ((prepare_read (by decide)).trans val27)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.dest+16,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x15).map (fun y => (y + (16#64),8))) = _
    rw [ptr27]; rfl
  have src28 : m28.regs.get? .x14 = some (word c.q.count) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have ex28 := Observed.RISCV64.execute_addi (prepared c.base 28 m28) _ (.Regidx 14) (.Regidx 14) 24 _
    (reg14 _ _ ((prepare_read (by decide)).trans src28)) (put14 _ _)
  let m29 := advanceRegister c.base 28 m28 .x14 (word c.q.count+24)
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x14 (word c.q.count+24) rfl (by decide) rfl ex28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have ptr29 : m29.regs.get? .x12 = some c.actions := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have val29 : m29.regs.get? .x14 = some (word c.q.count+24) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  let m30 := storeAdvanced p c.base 29 m29 (c.actions+16) (word c.q.count+24)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (word:=word c.q.count+24) (ptr:=c.actions) (a:=c.actions+16) e
    (.Regidx 14) (.Regidx 12) 16 rfl (countW e) (alignWrite e (countW e)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr29))
    (reg14 _ _ ((prepare_read (by decide)).trans val29)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.actions+16,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x12).map (fun y => (y + (16#64),8))) = _
    rw [ptr29]; rfl
  let m31 := redirect c.base 30 68 m30
  obtain ⟨h30,l31⟩ := l30.taken (j:=68) e (jump30 e l30)
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  refine ⟨m31,r24 (r25 (r26 (r27 (r28 (r29 (r30 (.done _))))))),l31,?_,?_⟩
  · exact (storeEq (storeEq (storeEq (storeEq mem (c.dest) (24) p) (c.dest+8) (3) p) (c.dest+16) (c.q.token) p) (c.actions+16) (word c.q.count+24) p)
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]

end Libp2p.OnAccepted.RISCV64
