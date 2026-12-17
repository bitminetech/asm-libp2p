import Proofs.OnDialRISCV64Action
noncomputable section
namespace Libp2p.OnDial.RISCV64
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



theorem sendFailed (e : Boundary c p s) (l : Live c p s t 27)
    (fit : 32 ≤ room c.q) (mem : t.mem = (allocated c p s).mem)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (32#64))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x17 : t.regs.get? .x17 = some (c.q.token)) :
    ∃ u, SegmentAt c t (failurePath c) u ∧ Live c p s u 94 ∧
      u.mem = (failed (storeWord p) c.actions c.q (allocated c p s)).mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m27 := t
  have l27 := l
  have ex27 := Observed.RISCV64.execute_addi (prepared c.base 27 m27) _ (.Regidx 0) (.Regidx 6) 9 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 27 m27) = .ok 0#64 _ from rfl) (put6 _ _)
  let m28 := advanceRegister c.base 27 m27 .x6 (9#64)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x6 (9#64) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have ptr28 : m28.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have val28 : m28.regs.get? .x5 = some (32#64) := by
    simp (disch := decide) only [m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  let m29 := storeAdvanced p c.base 28 m28 (c.dest) (32#64)
  obtain ⟨h28,l29⟩ := l28.store (j:=29) (word:=32#64) (ptr:=c.dest) (a:=c.dest) e
    (.Regidx 5) (.Regidx 15) 0 rfl (startW e (by omega)) (alignWrite e (startW e (by omega))) (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans ptr28))
    (reg5 _ _ ((prepare_read (by decide)).trans val28)) rfl
  have r28 : Recorded c (event c.base 28 (some (c.dest,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x15).map (fun y => (y + (0#64),8))) = _
    rw [ptr28]; simp
  have ptr29 : m29.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have val29 : m29.regs.get? .x6 = some (9#64) := by
    simp (disch := decide) only [m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  let m30 := storeAdvanced p c.base 29 m29 (c.dest+8) (9#64)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (word:=9#64) (ptr:=c.dest) (a:=c.dest+8) e
    (.Regidx 6) (.Regidx 15) 8 rfl (actionW e 8 (by decide) (by omega)) (alignWrite e (actionW e 8 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr29))
    (reg6 _ _ ((prepare_read (by decide)).trans val29)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.dest+8,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x15).map (fun y => (y + (8#64),8))) = _
    rw [ptr29]; rfl
  have ptr30 : m30.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have val30 : m30.regs.get? .x17 = some (c.q.token) := by
    simp (disch := decide) only [m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  let m31 := storeAdvanced p c.base 30 m30 (c.dest+16) (c.q.token)
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (word:=c.q.token) (ptr:=c.dest) (a:=c.dest+16) e
    (.Regidx 17) (.Regidx 15) 16 rfl (actionW e 16 (by decide) (by omega)) (alignWrite e (actionW e 16 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr30))
    (reg17 _ _ ((prepare_read (by decide)).trans val30)) rfl
  have r30 : Recorded c (event c.base 30 (some (c.dest+16,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x15).map (fun y => (y + (16#64),8))) = _
    rw [ptr30]; rfl
  have ex31 := Observed.RISCV64.execute_addi (prepared c.base 31 m31) _ (.Regidx 0) (.Regidx 7) 4 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 31 m31) = .ok 0#64 _ from rfl) (put7 _ _)
  let m32 := advanceRegister c.base 31 m31 .x7 (4#64)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x7 (4#64) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have ptr32 : m32.regs.get? .x15 = some c.dest := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have val32 : m32.regs.get? .x7 = some (4#64) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  let m33 := storeAdvanced p c.base 32 m32 (c.dest+24) (4#64)
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (word:=4#64) (ptr:=c.dest) (a:=c.dest+24) e
    (.Regidx 7) (.Regidx 15) 24 rfl (actionW e 24 (by decide) (by omega)) (alignWrite e (actionW e 24 (by decide) (by omega))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr32))
    (reg7 _ _ ((prepare_read (by decide)).trans val32)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.dest+24,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x15).map (fun y => (y + (24#64),8))) = _
    rw [ptr32]; rfl
  have src33 : m33.regs.get? .x14 = some (word c.q.count) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have ex33 := Observed.RISCV64.execute_addi (prepared c.base 33 m33) _ (.Regidx 14) (.Regidx 14) 32 _
    (reg14 _ _ ((prepare_read (by decide)).trans src33)) (put14 _ _)
  let m34 := advanceRegister c.base 33 m33 .x14 (word c.q.count+32)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x14 (word c.q.count+32) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have ptr34 : m34.regs.get? .x12 = some c.actions := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  have val34 : m34.regs.get? .x14 = some (word c.q.count+32) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]
  let m35 := storeAdvanced p c.base 34 m34 (c.actions+16) (word c.q.count+32)
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (word:=word c.q.count+32) (ptr:=c.actions) (a:=c.actions+16) e
    (.Regidx 14) (.Regidx 12) 16 rfl (countW e) (alignWrite e (countW e)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr34))
    (reg14 _ _ ((prepare_read (by decide)).trans val34)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.actions+16,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x12).map (fun y => (y + (16#64),8))) = _
    rw [ptr34]; rfl
  let m36 := redirect c.base 35 94 m35
  obtain ⟨h35,l36⟩ := l35.taken (j:=94) e (jump35 e l35)
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  refine ⟨m36,r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (.done _))))))))),l36,?_,?_⟩
  · exact storeEq (storeEq (storeEq (storeEq (storeEq mem (c.dest) (32#64) p) (c.dest+8) (9#64) p) (c.dest+16) (c.q.token) p) (c.dest+24) (4#64) p) (c.actions+16) (word c.q.count+32) p
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x12,x14,x15,x17,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
