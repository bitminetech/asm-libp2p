import Proofs.SeenAddRISCV64Post
noncomputable section
namespace Libp2p.SeenAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem reload (e : Boundary c p s) (l : Live c p s t 21)
    (mem : t.mem = (indexed c p s).mem) (x2 : t.regs.get? .x2 = some c.frame) :
    ∃ u, SegmentAt c t (reloadPath c) u ∧ Live c p s u 31 ∧ u.mem = (reported c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (c.row) := by
  have d := ((indexedPost e).same mem).delta
  let m21 := t
  have l21 := l
  have ptr21 : m21.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok21 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (.inr (.inl rfl))⟩
  have read21 : loadWord p m21 (c.frame+8) = c.state := by
    exact keep8 e (d.same (u:=m21) rfl)
  let m22 := advanceRegister c.base 21 m21 .x10 (c.state)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok21 (alignRead e ok21) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr21))
    read21 put10 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+8,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr21]; rfl
  have ptr22 : m22.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok22 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩
  have read22 : loadWord p m22 (c.frame+16) = c.request := by
    exact keep16 e (d.same (u:=m22) rfl)
  let m23 := advanceRegister c.base 22 m22 .x11 (c.request)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.frame) (a:=c.frame+16) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok22 (alignRead e ok22) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr22))
    read22 put11 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.frame+16,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr22]; rfl
  have ptr23 : m23.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok23 : c.readable (c.frame+24) 8  := ⟨rfl,.inl (.inr (.inr (.inr (rfl))))⟩
  have read23 : loadWord p m23 (c.frame+24) = c.output := by
    exact keep24 e (d.same (u:=m23) rfl)
  let m24 := advanceRegister c.base 23 m23 .x12 (c.output)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=c.frame) (a:=c.frame+24) (word:=c.output) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok23 (alignRead e ok23) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr23))
    read23 put12 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.frame+24,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr23]; rfl
  have ptr24 : m24.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok24 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨24,by decide,by decide,rfl⟩)))⟩
  have read24 : loadWord p m24 (c.request+24) = word c.q.head := by
    have h := requestAt e ((ownedChange e d).same (u:=m24) rfl) 24 (by decide)
    exact h.trans e.inputs.entry
  let m25 := advanceRegister c.base 24 m24 .x13 (word c.q.head)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=(c.request)) (a:=c.request+24) (word:=word c.q.head) e
    (.Regidx 11) (.Regidx 13) 24 .x13 id rfl ok24 (alignRead e ok24) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr24))
    read24 put13 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.request+24,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr24]; rfl
  have ptr25 : m25.regs.get? .x12 = some c.output := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have val25 : m25.regs.get? .x13 = some (word c.q.head) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  let m26 := storeAdvanced p c.base 25 m25 (c.output) (word c.q.head)
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (word:=word c.q.head) (ptr:=c.output) (a:=c.output) e
    (.Regidx 13) (.Regidx 12) 0 rfl (.inr (.inl rfl) : c.writable c.output) (alignWrite e (.inr (.inl rfl) : c.writable c.output)) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr25))
    (reg13 _ _ ((prepare_read (by decide)).trans val25)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.output,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr25]; simp
  have updated : m26.mem = (reported c p s).mem := storeEq mem _ _ p
  have ptr26 : m26.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok26 : c.readable (c.state+1368) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read26 : loadWord p m26 (c.state+1368) = word c.q.entries := by
    exact ((reportedPost e).same updated).table
  let m27 := advanceRegister c.base 26 m26 .x14 (word c.q.entries)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=(c.state)) (a:=c.state+1368) (word:=word c.q.entries) e
    (.Regidx 10) (.Regidx 14) 1368 .x14 id rfl ok26 (alignRead e ok26) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr26))
    read26 put14 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.state+1368,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x10).map (fun y => (y + (1368#64),8))) = _
    rw [ptr26]; rfl
  have ex27 := Observed.RISCV64.execute_addi (prepared c.base 27 m27) _ (.Regidx 0) (.Regidx 15) 96 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 27 m27) = .ok 0#64 _ from rfl) (put15 _ _)
  let m28 := advanceRegister c.base 27 m27 .x15 (96#64)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x15 (96#64) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have lhs28 : m28.regs.get? .x13 = some (word c.q.head) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have rhs28 : m28.regs.get? .x15 = some (96#64) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ex28 := ShellSize.RISCV64.execute_multiply (prepared c.base 28 m28) (.Regidx 13) (.Regidx 15) (.Regidx 15) _ _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs28)) (reg15 _ _ ((prepare_read (by decide)).trans rhs28)) (put15 _ _)
  let m29 := advanceRegister c.base 28 m28 .x15 (word c.q.head * 96)
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x15 (word c.q.head * 96) rfl (by decide) rfl ex28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have lhs29 : m29.regs.get? .x15 = some (word c.q.head * 96) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have rhs29 : m29.regs.get? .x14 = some (word c.q.entries) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ex29 := Observed.RISCV64.execute_add (prepared c.base 29 m29) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs29)) (reg14 _ _ ((prepare_read (by decide)).trans rhs29)) (put14 _ _)
  let m30 := advanceRegister c.base 29 m29 .x14 (word c.q.head * 96 + word c.q.entries)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x14 (word c.q.head * 96 + word c.q.entries) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have lhs30 : m30.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have rhs30 : m30.regs.get? .x14 = some ((word c.q.head * 96 + word c.q.entries)) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ex30 := Observed.RISCV64.execute_add (prepared c.base 30 m30) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs30)) (reg14 _ _ ((prepare_read (by decide)).trans rhs30)) (put14 _ _)
  let m31 := advanceRegister c.base 30 m30 .x14 (c.state + (word c.q.head * 96 + word c.q.entries))
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x14 (c.state + (word c.q.head * 96 + word c.q.entries)) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  refine ⟨m31,r21 (r22 (r23 (r24 (r25 (r26 (r27 (r28 (r29 (r30 (.done _)))))))))),l31,updated,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,Call.row,row,BitVec.add_zero]

end Libp2p.SeenAdd.RISCV64
