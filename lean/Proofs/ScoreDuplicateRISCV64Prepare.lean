import Proofs.ScoreDuplicateRISCV64Ready
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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



theorem prepareArgs (e : Boundary c p s)
    (l26 : Live c p s t 26) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (z : t.regs.get? .x15 = some (word c.q.peer)) (x : t.regs.get? .x16 = some (word c.q.topic)) :
    ∃ u, Segment c.base c.caller t (preparePath c) u ∧ Live c p s u 31 ∧ Ready s u ∧
      u.mem = (buffered 0 c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some (c.frame+40) := by
  let m26 := t
  have ptr26 : m26.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  have val26 : m26.regs.get? .x15 = some (word c.q.peer) := by
    simp (disch := decide) only [m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  let m27 := storeAdvanced p c.base 26 m26 (c.frame+40) (word c.q.peer)
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (word:=word c.q.peer) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 15) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr26))
    (reg15 _ _ ((prepare_read (by decide)).trans val26)) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+40,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr26]; rfl
  have ptr27 : m27.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  have val27 : m27.regs.get? .x16 = some (word c.q.topic) := by
    simp (disch := decide) only [m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  let m28 := storeAdvanced p c.base 27 m27 (c.frame+48) (word c.q.topic)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (word:=word c.q.topic) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 16) (.Regidx 2) 48 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr27))
    (reg16 _ _ ((prepare_read (by decide)).trans val27)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+48,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr27]; rfl
  have ex28 := Observed.RISCV64.execute_addi (prepared c.base 28 m28) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 28 m28) = .ok 0#64 _ from rfl) (put14 _ _)
  let m29 := advanceRegister c.base 28 m28 .x14 (0#64)
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x14 (0#64) rfl (by decide) rfl ex28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have ptr29 : m29.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  have val29 : m29.regs.get? .x14 = some (0#64) := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  let m30 := storeAdvanced p c.base 29 m29 (c.frame+56) (0#64)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (word:=0#64) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 14) (.Regidx 2) 56 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr29))
    (reg14 _ _ ((prepare_read (by decide)).trans val29)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+56,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr29]; rfl
  have src30 : m30.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  have ex30 := Observed.RISCV64.execute_addi (prepared c.base 30 m30) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src30)) (put11 _ _)
  let m31 := advanceRegister c.base 30 m30 .x11 (c.frame+40)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x11 (c.frame+40) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have a27 : Ready s m27 := armed.store _ _ _ _ _
  have a28 : Ready s m28 := a27.store _ _ _ _ _
  have a29 : Ready s m29 := a28.advance _ _ _ _ rfl
  have a30 : Ready s m30 := a29.store _ _ _ _ _
  have a31 : Ready s m31 := a30.advance _ _ _ _ rfl
  refine ⟨m31,r26 (r27 (r28 (r29 (r30 (.done _))))),l31,a31,?_,?_,?_,?_⟩
  · exact storeEq (storeEq (storeEq mem (c.frame+40) (word c.q.peer) p) (c.frame+48)
      (word c.q.topic) p) (c.frame+56) 0 p
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  · simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]

theorem penaltyArgs (e : Boundary c p s)
    (l33 : Live c p s t 33) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (z : t.regs.get? .x15 = some (word c.q.peer)) (x : t.regs.get? .x16 = some (word c.q.topic)) :
    ∃ u, Segment c.base c.caller t (penaltyPath c) u ∧ Live c p s u 38 ∧ Ready s u ∧
      u.mem = (buffered 1 c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some (c.frame+40) := by
  let m33 := t
  have ptr33 : m33.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  have val33 : m33.regs.get? .x15 = some (word c.q.peer) := by
    simp (disch := decide) only [m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  let m34 := storeAdvanced p c.base 33 m33 (c.frame+40) (word c.q.peer)
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (word:=word c.q.peer) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 15) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr33))
    (reg15 _ _ ((prepare_read (by decide)).trans val33)) rfl
  have r33 : Recorded c (event c.base 33 (some (c.frame+40,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr33]; rfl
  have ptr34 : m34.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  have val34 : m34.regs.get? .x16 = some (word c.q.topic) := by
    simp (disch := decide) only [m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  let m35 := storeAdvanced p c.base 34 m34 (c.frame+48) (word c.q.topic)
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (word:=word c.q.topic) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 16) (.Regidx 2) 48 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr34))
    (reg16 _ _ ((prepare_read (by decide)).trans val34)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.frame+48,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr34]; rfl
  have ex35 := Observed.RISCV64.execute_addi (prepared c.base 35 m35) _ (.Regidx 0) (.Regidx 14) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 35 m35) = .ok 0#64 _ from rfl) (put14 _ _)
  let m36 := advanceRegister c.base 35 m35 .x14 (1#64)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x14 (1#64) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have ptr36 : m36.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  have val36 : m36.regs.get? .x14 = some (1#64) := by
    simp (disch := decide) only [m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  let m37 := storeAdvanced p c.base 36 m36 (c.frame+56) (1#64)
  obtain ⟨h36,l37⟩ := l36.store (j:=37) (word:=1#64) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 14) (.Regidx 2) 56 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr36))
    (reg14 _ _ ((prepare_read (by decide)).trans val36)) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+56,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr36]; rfl
  have src37 : m37.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  have ex37 := Observed.RISCV64.execute_addi (prepared c.base 37 m37) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src37)) (put11 _ _)
  let m38 := advanceRegister c.base 37 m37 .x11 (c.frame+40)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x11 (c.frame+40) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have a34 : Ready s m34 := armed.store _ _ _ _ _
  have a35 : Ready s m35 := a34.store _ _ _ _ _
  have a36 : Ready s m36 := a35.advance _ _ _ _ rfl
  have a37 : Ready s m37 := a36.store _ _ _ _ _
  have a38 : Ready s m38 := a37.advance _ _ _ _ rfl
  refine ⟨m38,r33 (r34 (r35 (r36 (r37 (.done _))))),l38,a38,?_,?_,?_,?_⟩
  · exact storeEq (storeEq (storeEq mem (c.frame+40) (word c.q.peer) p) (c.frame+48)
      (word c.q.topic) p) (c.frame+56) 1 p
  · simp (disch := decide) only [m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  · simp (disch := decide) only [m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]
  · simp (disch := decide) only [m38,m37,m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterDelivery_other,enterInvalid_other,sp,st,z,x,BitVec.add_zero]

end Libp2p.ScoreDuplicate.RISCV64
