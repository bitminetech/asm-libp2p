import Proofs.OnPartialScoreRISCV64Lookup
noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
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



theorem prepare (e : Boundary c p s)
    (l26 : Live c p s t 26) (armed : Ready s t) (mem : t.mem = (located c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (preparePath c) u ∧
      Live c p s u (if c.q.decision ≠ 1#64 then 35 else 33) ∧
      Ready s u ∧ u.mem = (buffered c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some (c.frame+40) := by
  let m26 := t
  have d : Delta p c.rest (spills c p s) t := (locatedRest e).same mem
  have ptr26 : m26.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  have ok26 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (ok16 c)⟩
  have read26 : loadWord p m26 (c.frame+16) = c.state := by
    exact keep16 e d
  let m27 := advanceRegister c.base 26 m26 .x10 (c.state)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok26 (alignRead e ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr26))
    read26 put10 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+16,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr26]; rfl
  have ptr27 : m27.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  have ok27 : c.readable (c.frame+24) 8  := ⟨rfl,.inl (ok24 c)⟩
  have read27 : loadWord p m27 (c.frame+24) = c.request := by
    exact keep24 e d
  let m28 := advanceRegister c.base 27 m27 .x13 (c.request)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 13) 24 .x13 id rfl ok27 (alignRead e ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr27))
    read27 put13 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+24,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr27]; rfl
  have ptr28 : m28.regs.get? .x13 = some (c.request) := by
    simp (disch := decide) only [m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  have ok28 : c.readable (c.request+280) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read28 : loadWord p m28 (c.request+280) = c.q.decision := by
    exact (requestAt e (ownedChange e d) 280 (by decide)).trans e.inputs.decision
  let m29 := advanceRegister c.base 28 m28 .x13 (c.q.decision)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=(c.request)) (a:=c.request+280) (word:=c.q.decision) e
    (.Regidx 13) (.Regidx 13) 280 .x13 id rfl ok28 (alignRead e ok28) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put13 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.request+280,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x13).map (fun y => (y + (280#64),8))) = _
    rw [ptr28]; rfl
  have ex29 := Observed.RISCV64.execute_addi (prepared c.base 29 m29) _ (.Regidx 0) (.Regidx 14) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 29 m29) = .ok 0#64 _ from rfl) (put14 _ _)
  let m30 := advanceRegister c.base 29 m29 .x14 (1#64)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x14 (1#64) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have ptr30 : m30.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  have val30 : m30.regs.get? .x14 = some (1#64) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  let m31 := storeAdvanced p c.base 30 m30 (c.frame+56) (1#64)
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (word:=1#64) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 14) (.Regidx 2) 56 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr30))
    (reg14 _ _ ((prepare_read (by decide)).trans val30)) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+56,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr30]; rfl
  have src31 : m31.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  have ex31 := Observed.RISCV64.execute_addi (prepared c.base 31 m31) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src31)) (put11 _ _)
  let m32 := advanceRegister c.base 31 m31 .x11 (c.frame+40)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x11 (c.frame+40) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have bl : m32.regs.get? .x13 = some (c.q.decision) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  have br : m32.regs.get? .x14 = some (1#64) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  let m33 := go c.base 32 35 m32 (c.q.decision ≠ 1#64)
  obtain ⟨h32,l33⟩ := l32.choose (j:=35) (k:=33) e rfl (c.q.decision ≠ 1#64) (branch32 e l32 bl br)
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have a27 : Ready s m27 := armed.advance _ _ _ _ rfl
  have a28 : Ready s m28 := a27.advance _ _ _ _ rfl
  have a29 : Ready s m29 := a28.advance _ _ _ _ rfl
  have a30 : Ready s m30 := a29.advance _ _ _ _ rfl
  have a31 : Ready s m31 := a30.store _ _ _ _ _
  have a32 : Ready s m32 := a31.advance _ _ _ _ rfl
  have a33 : Ready s m33 := a32.test _ _ _ _
  refine ⟨m33,r26 (r27 (r28 (r29 (r30 (r31 (r32 (.done _))))))),l33,a33,(go_mem _ _ _ _ _).trans (storeEq mem (c.frame+56) 1 p),?_,?_,?_⟩
  · simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  · simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  · simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]

end Libp2p.OnPartialScore.RISCV64
