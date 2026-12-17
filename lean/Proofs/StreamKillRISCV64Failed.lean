import Proofs.StreamKillRISCV64Called
noncomputable section
namespace Libp2p.StreamKill.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem stepFailed (e : Boundary c p s) (d : Args c p s t)
    (b13 : c.q.kind ≠ 3)
    (b21 : ¬(c.q.kind ≠ 0))
    (b23 : ¬(flags c.q &&& 1 = 0))
    (b25 : ¬(c.q.target ≠ 3))
    (b27 : ¬(room c.q < 32)) :
    ∃ u, Segment c.base c.caller t (suffixPath c) u ∧ Called c p s u := by
  let m21 := t
  have l21 := d.live
  rw [if_pos b13] at l21
  have enough : ¬room c.q < 24 := fun h => b27 (Nat.lt_trans (show (room c.q).toNat < 24 from h) (show 24 < 32 by decide))
  have left21 : m21.regs.get? .x15 = some (c.q.kind) := by
    simp (disch := decide) only [m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m22 := proceed c.base 24 m21
  have ex21 := branch24 e l21 left21
  dsimp only at ex21
  erw [if_neg b21] at ex21
  obtain ⟨h21,l22⟩ := l21.fall (j:=25) e rfl ex21
  have r21 : Recorded c (event c.base 24) m21 m22 := h21.recorded rfl
  have src22 : m22.regs.get? .x14 = some (flags c.q) := by
    simp (disch := decide) only [m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have ex22 := ShellSize.RISCV64.execute_andi (prepared c.base 25 m22) _ (.Regidx 14) (.Regidx 7) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans src22)) (put7 _ _)
  let m23 := advanceRegister c.base 25 m22 .x7 (flags c.q &&& 1)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=26) e .x7 (flags c.q &&& 1) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 25) m22 m23 := h22.recorded rfl
  have left23 : m23.regs.get? .x7 = some (flags c.q &&& 1) := by
    simp (disch := decide) only [m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m24 := proceed c.base 26 m23
  have ex23 := branch26 e l23 left23
  dsimp only at ex23
  erw [if_neg b23] at ex23
  obtain ⟨h23,l24⟩ := l23.fall (j:=27) e rfl ex23
  have r23 : Recorded c (event c.base 26) m23 m24 := h23.recorded rfl
  have ptr24 : m24.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have ok24 : c.readable (c.state+slot c.q+352) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  have read24 : loadWord p m24 (c.state+slot c.q+352) = c.q.target := by
    have eq24 : m24.mem = (spills c p s).mem := d.mem
    rw [sameRead p eq24,readField e (.inr (.inr (.inr (.inr (.inr (.inl rfl))))) : c.field (c.state+slot c.q+352))]
    exact e.inputs.2.2.2.2.2.1
  let m25 := advanceRegister c.base 27 m24 .x15 (c.q.target)
  obtain ⟨h24,l25⟩ := l24.load (j:=28) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+352) (word:=c.q.target) e
    (.Regidx 13) (.Regidx 15) 352 .x15 id rfl ok24 (alignRead e ok24) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr24))
    read24 put15 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 27 (some (c.state+slot c.q+352,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 27 ((m24.regs.get? .x13).map (fun y => (y + (352#64),8))) = _
    rw [ptr24]; rfl
  have left25 : m25.regs.get? .x15 = some (c.q.target) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have right25 : m25.regs.get? .x6 = some (3#64) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m26 := proceed c.base 28 m25
  have ex25 := branch28 e l25 left25 right25
  dsimp only at ex25
  erw [if_neg b25] at ex25
  obtain ⟨h25,l26⟩ := l25.fall (j:=29) e rfl ex25
  have r25 : Recorded c (event c.base 28) m25 m26 := h25.recorded rfl
  have ex26 := Observed.RISCV64.execute_addi (prepared c.base 29 m26) _ (.Regidx 0) (.Regidx 6) 32 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 29 m26) = .ok 0#64 _ from rfl) (put6 _ _)
  let m27 := advanceRegister c.base 29 m26 .x6 (32#64)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=30) e .x6 (32#64) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 29) m26 m27 := h26.recorded rfl
  have left27 : m27.regs.get? .x16 = some (room c.q) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have right27 : m27.regs.get? .x6 = some (32#64) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m28 := proceed c.base 30 m27
  have ex27 := branch30 e l27 left27 right27
  dsimp only at ex27
  erw [if_neg b27] at ex27
  obtain ⟨h27,l28⟩ := l27.fall (j:=31) e rfl ex27
  have r27 : Recorded c (event c.base 30) m27 m28 := h27.recorded rfl
  have ptr28 : m28.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have ok28 : c.readable (c.state+slot c.q+48) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩
  have read28 : loadWord p m28 (c.state+slot c.q+48) = c.q.failure.tag := by
    have eq28 : m28.mem = (spills c p s).mem := d.mem
    rw [sameRead p eq28,readField e (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.field (c.state+slot c.q+48))]
    exact e.inputs.2.2.2.2.2.2.1
  let m29 := advanceRegister c.base 31 m28 .x7 (c.q.failure.tag)
  obtain ⟨h28,l29⟩ := l28.load (j:=32) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+48) (word:=c.q.failure.tag) e
    (.Regidx 13) (.Regidx 7) 48 .x7 id rfl ok28 (alignRead e ok28) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put7 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 31 (some (c.state+slot c.q+48,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 31 ((m28.regs.get? .x13).map (fun y => (y + (48#64),8))) = _
    rw [ptr28]; rfl
  have ptr29 : m29.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have ok29 : c.readable (c.request+168) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read29 : loadWord p m29 (c.request+168) = c.q.failure.reason := by
    have eq29 : m29.mem = (spills c p s).mem := d.mem
    rw [sameRead p eq29,readField e (.inr (.inr (.inl rfl)) : c.field (c.request+168))]
    exact e.inputs.2.2.1
  let m30 := advanceRegister c.base 32 m29 .x28 (c.q.failure.reason)
  obtain ⟨h29,l30⟩ := l29.load (j:=33) (ptr:=c.request) (a:=c.request+168) (word:=c.q.failure.reason) e
    (.Regidx 11) (.Regidx 28) 168 .x28 id rfl ok29 (alignRead e ok29) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr29))
    read29 put28 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 32 (some (c.request+168,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 32 ((m29.regs.get? .x11).map (fun y => (y + (168#64),8))) = _
    rw [ptr29]; rfl
  have ok30 : c.writable (c.dest+24) := .inr (.inr ⟨b27,rfl⟩)
  have ptr30 : m30.regs.get? .x17 = some c.dest := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have val30 : m30.regs.get? .x28 = some (c.q.failure.reason) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m31 := storeAdvanced p c.base 33 m30 (c.dest+24) (c.q.failure.reason)
  obtain ⟨h30,l31⟩ := l30.store (j:=34) (word:=c.q.failure.reason) (ptr:=c.dest) (a:=c.dest+24) e
    (.Regidx 28) (.Regidx 17) 24 rfl ok30 (alignWrite e ok30) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr30))
    (reg28 _ _ ((prepare_read (by decide)).trans val30)) rfl
  have r30 : Recorded c (event c.base 33 (some (c.dest+24,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 33 ((m30.regs.get? .x17).map (fun y => (y + (24#64),8))) = _
    rw [ptr30]; rfl
  have eq31 := storeEq (d.mem) (c.dest+24) (c.q.failure.reason) p
  have ch31 := actionWrite e (a:=c.dest+24) (.inr ⟨b27,rfl⟩) ((Delta.refl p c.edits (spills c p s)).same d.mem) (c.q.failure.reason)
  have ex31 := Observed.RISCV64.execute_addi (prepared c.base 34 m31) _ (.Regidx 0) (.Regidx 28) 12 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 34 m31) = .ok 0#64 _ from rfl) (put28 _ _)
  let m32 := advanceRegister c.base 34 m31 .x28 (12#64)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=35) e .x28 (12#64) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 34) m31 m32 := h31.recorded rfl
  have lhs32 : m32.regs.get? .x5 = some (count c.q) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have rhs32 : m32.regs.get? .x6 = some (32#64) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have ex32 := Observed.RISCV64.execute_add (prepared c.base 35 m32) _ (.Regidx 6) (.Regidx 5) (.Regidx 5) _ _
    (reg5 _ _ ((prepare_read (by decide)).trans lhs32)) (reg6 _ _ ((prepare_read (by decide)).trans rhs32)) (put5 _ _)
  let m33 := advanceRegister c.base 35 m32 .x5 (count c.q + 32#64)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=36) e .x5 (count c.q + 32#64) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 35) m32 m33 := h32.recorded rfl
  have ok33 : c.writable (c.actions+16) := .inr (.inl ⟨enough,.inl rfl⟩)
  have ptr33 : m33.regs.get? .x12 = some c.actions := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have val33 : m33.regs.get? .x5 = some (count c.q + 32#64) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m34 := storeAdvanced p c.base 36 m33 (c.actions+16) (count c.q + 32#64)
  obtain ⟨h33,l34⟩ := l33.store (j:=37) (word:=count c.q + 32#64) (ptr:=c.actions) (a:=c.actions+16) e
    (.Regidx 5) (.Regidx 12) 16 rfl ok33 (alignWrite e ok33) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr33))
    (reg5 _ _ ((prepare_read (by decide)).trans val33)) rfl
  have r33 : Recorded c (event c.base 36 (some (c.actions+16,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 36 ((m33.regs.get? .x12).map (fun y => (y + (16#64),8))) = _
    rw [ptr33]; rfl
  have eq34 := storeEq (eq31) (c.actions+16) (count c.q + 32#64) p
  have ch34 := actionWrite e (a:=c.actions+16) (.inl ⟨enough,.inl rfl⟩) (ch31) (count c.q + 32#64)
  have ok34 : c.writable (c.dest) := .inr (.inl ⟨enough,.inr (.inl rfl)⟩)
  have ptr34 : m34.regs.get? .x17 = some c.dest := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have val34 : m34.regs.get? .x6 = some (32#64) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m35 := storeAdvanced p c.base 37 m34 (c.dest) (32#64)
  obtain ⟨h34,l35⟩ := l34.store (j:=38) (word:=32#64) (ptr:=c.dest) (a:=c.dest) e
    (.Regidx 6) (.Regidx 17) 0 rfl ok34 (alignWrite e ok34) (BitVec.add_zero _)
    (reg17 _ _ ((prepare_read (by decide)).trans ptr34))
    (reg6 _ _ ((prepare_read (by decide)).trans val34)) rfl
  have r34 : Recorded c (event c.base 37 (some (c.dest,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 37 ((m34.regs.get? .x17).map (fun y => (y + (0#64),8))) = _
    rw [ptr34]; simp
  have eq35 := storeEq (eq34) (c.dest) (32#64) p
  have ch35 := actionWrite e (a:=c.dest) (.inl ⟨enough,.inr (.inl rfl)⟩) (ch34) (32#64)
  have ok35 : c.writable (c.dest+8) := .inr (.inl ⟨enough,.inr (.inr (.inl rfl))⟩)
  have ptr35 : m35.regs.get? .x17 = some c.dest := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have val35 : m35.regs.get? .x28 = some (12#64) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m36 := storeAdvanced p c.base 38 m35 (c.dest+8) (12#64)
  obtain ⟨h35,l36⟩ := l35.store (j:=39) (word:=12#64) (ptr:=c.dest) (a:=c.dest+8) e
    (.Regidx 28) (.Regidx 17) 8 rfl ok35 (alignWrite e ok35) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr35))
    (reg28 _ _ ((prepare_read (by decide)).trans val35)) rfl
  have r35 : Recorded c (event c.base 38 (some (c.dest+8,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 38 ((m35.regs.get? .x17).map (fun y => (y + (8#64),8))) = _
    rw [ptr35]; rfl
  have eq36 := storeEq (eq35) (c.dest+8) (12#64) p
  have ch36 := actionWrite e (a:=c.dest+8) (.inl ⟨enough,.inr (.inr (.inl rfl))⟩) (ch35) (12#64)
  have ok36 : c.writable (c.dest+16) := .inr (.inl ⟨enough,.inr (.inr (.inr (rfl)))⟩)
  have ptr36 : m36.regs.get? .x17 = some c.dest := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have val36 : m36.regs.get? .x7 = some (c.q.failure.tag) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m37 := storeAdvanced p c.base 39 m36 (c.dest+16) (c.q.failure.tag)
  obtain ⟨h36,l37⟩ := l36.store (j:=40) (word:=c.q.failure.tag) (ptr:=c.dest) (a:=c.dest+16) e
    (.Regidx 7) (.Regidx 17) 16 rfl ok36 (alignWrite e ok36) rfl
    (reg17 _ _ ((prepare_read (by decide)).trans ptr36))
    (reg7 _ _ ((prepare_read (by decide)).trans val36)) rfl
  have r36 : Recorded c (event c.base 39 (some (c.dest+16,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 39 ((m36.regs.get? .x17).map (fun y => (y + (16#64),8))) = _
    rw [ptr36]; rfl
  have eq37 := storeEq (eq36) (c.dest+16) (c.q.failure.tag) p
  have ch37 := actionWrite e (a:=c.dest+16) (.inl ⟨enough,.inr (.inr (.inr (rfl)))⟩) (ch36) (c.q.failure.tag)
  have path : suffixPath c = pathFailed c := by
    unfold suffixPath
    grind
  have how : delivery c.q = .failed := by
    unfold delivery notice
    grind
  have eq : m37.mem = (pending c p s).mem := by
    rw [pending,emit,how]
    exact eq37
  have changes : Delta p c.edits (spills c p s) m37 := ch37
  have sp : m37.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have x : m37.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have y : m37.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  obtain ⟨r37,done⟩ := dispatch e l37 sp x y eq changes
  rw [path]
  exact ⟨_,r21 (r22 (r23 (r24 (r25 (r26 (r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (r36 (r37 (.done _))))))))))))))))),done⟩

end Libp2p.StreamKill.RISCV64
