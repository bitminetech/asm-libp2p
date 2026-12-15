import Proofs.ConnOutRISCV64Resume

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


structure Loop (c : Call) (p : Mapping) (s t m : Machine) (i : Nat) : Prop where
  live : Live c p s t 18
  mem : t.mem = m.mem
  diff : Delta p (edits c) (stage c p s) m
  sp : t.regs.get? .x2 = some c.frameBase
  code : t.regs.get? .x10 = some (status c.q)
  src : t.regs.get? .x11 = some (c.frameBase+40)
  idx : t.regs.get? .x12 = some (BitVec.ofNat 64 i)
  len : t.regs.get? .x13 = some (BitVec.ofNat 64 c.q.message.total)
  dst : t.regs.get? .x15 = some (dest c.conn c.q)

theorem ready (e : Boundary c p s) (f : fits c.q) (h : Resume c p s t 11) :
    ∃ u, Segment c.base c.caller t (prepare c) u ∧ Loop c p s u (booked c p s) 0 := by
  let t11 := t
  have l11 := h.live
  have r11_2 := h.sp
  have r11_10 := h.code
  have ptr := (unchangedWord e (altered e) 16 (by decide) (by decide)).trans (savedConn e)
  have len := (unchangedWord e (altered e) 32 (by decide) (by decide)).trans (stagedWire e).1
  let t12 := advanceRegister c.base 11 t11 .x14 (c.conn)
  obtain ⟨h11,l12⟩ := l11.load (j := 12) (word := c.conn) (ptr := c.frameBase) (a := (c.frameBase+16)) e
    (.Regidx 2) (.Regidx 14) 16 .x14 (fun v => v) rfl (.stack 16 (.inr (.inl rfl)))
    (aligned e 16 (by decide)) rfl (read_x2 _ _ ((prepare_read (by decide)).trans r11_2))
    ((sameMem p h.mem _ _).trans ptr) put14 rfl (by decide) rfl
  have edge11 : Recorded c (event c.base 11 (some ((c.frameBase+16),8))) t11 t12 := by
    apply h11.recorded
    change event c.base 11 ((t11.regs.get? .x2).map (fun x => (x + 16#64,8))) = _
    rw [r11_2]; rfl
  have r12_14 : t12.regs.get? .x14 = some (c.conn) := advance_known _ _ _ _ _ (by decide)
  have r12_2 : t12.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r11_2
  have r12_10 : t12.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r11_10
  let t13 := advanceRegister c.base 12 t12 .x15 (BitVec.ofNat 64 c.q.used)
  obtain ⟨h12,l13⟩ := l12.load (j := 13) (word := BitVec.ofNat 64 c.q.used) (ptr := c.frameBase) (a := (c.frameBase+24)) e
    (.Regidx 2) (.Regidx 15) 24 .x15 (fun v => v) rfl (.stack 24 (.inr (.inr (.inl rfl))))
    (aligned e 24 (by decide)) rfl (read_x2 _ _ ((prepare_read (by decide)).trans r12_2))
    ((sameMem p h.mem _ _).trans (offsetWord e f)) put15 rfl (by decide) rfl
  have edge12 : Recorded c (event c.base 12 (some ((c.frameBase+24),8))) t12 t13 := by
    apply h12.recorded
    change event c.base 12 ((t12.regs.get? .x2).map (fun x => (x + 24#64,8))) = _
    rw [r12_2]; rfl
  have r13_15 : t13.regs.get? .x15 = some (BitVec.ofNat 64 c.q.used) := advance_known _ _ _ _ _ (by decide)
  have r13_2 : t13.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r12_2
  have r13_10 : t13.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r12_10
  have r13_14 : t13.regs.get? .x14 = some (c.conn) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r12_14
  let t14 := advanceRegister c.base 13 t13 .x14 (c.conn+160)
  have ex13 := Observed.RISCV64.execute_addi (prepared c.base 13 t13) _ (.Regidx 14) (.Regidx 14) 160#12 (c.conn)
    (reg14 _ _ ((prepare_read (by decide)).trans r13_14)) (put14 _ _)
  have sum13 : (c.conn) + sign_extend (m := 64) (160#12) = (c.conn+160) := rfl
  rw [sum13] at ex13
  obtain ⟨h13,l14⟩ := l13.writeReg (j := 14) e .x14 (c.conn+160) rfl (by decide) rfl ex13
  have edge13 : Recorded c (event c.base 13) t13 t14 := h13.recorded rfl
  have r14_14 : t14.regs.get? .x14 = some (c.conn+160) := advance_known _ _ _ _ _ (by decide)
  have r14_2 : t14.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r13_2
  have r14_10 : t14.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r13_10
  have r14_15 : t14.regs.get? .x15 = some (BitVec.ofNat 64 c.q.used) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r13_15
  let t15 := advanceRegister c.base 14 t14 .x15 (dest c.conn c.q)
  have ex14 := Observed.RISCV64.execute_add (prepared c.base 14 t14) _ (.Regidx 15) (.Regidx 14) (.Regidx 15)
    (c.conn+160) (BitVec.ofNat 64 c.q.used) (reg14 _ _ ((prepare_read (by decide)).trans r14_14)) (reg15 _ _ ((prepare_read (by decide)).trans r14_15)) (put15 _ _)
  obtain ⟨h14,l15⟩ := l14.writeReg (j := 15) e .x15 (dest c.conn c.q) rfl (by decide) rfl ex14
  have edge14 : Recorded c (event c.base 14) t14 t15 := h14.recorded rfl
  have r15_15 : t15.regs.get? .x15 = some (dest c.conn c.q) := advance_known _ _ _ _ _ (by decide)
  have r15_2 : t15.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r14_2
  have r15_10 : t15.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r14_10
  let t16 := advanceRegister c.base 15 t15 .x11 (c.frameBase+40)
  have ex15 := Observed.RISCV64.execute_addi (prepared c.base 15 t15) _ (.Regidx 2) (.Regidx 11) 40#12 (c.frameBase)
    (read_x2 _ _ ((prepare_read (by decide)).trans r15_2)) (put11 _ _)
  have sum15 : (c.frameBase) + sign_extend (m := 64) (40#12) = (c.frameBase+40) := rfl
  rw [sum15] at ex15
  obtain ⟨h15,l16⟩ := l15.writeReg (j := 16) e .x11 (c.frameBase+40) rfl (by decide) rfl ex15
  have edge15 : Recorded c (event c.base 15) t15 t16 := h15.recorded rfl
  have r16_11 : t16.regs.get? .x11 = some (c.frameBase+40) := advance_known _ _ _ _ _ (by decide)
  have r16_2 : t16.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r15_2
  have r16_10 : t16.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r15_10
  have r16_15 : t16.regs.get? .x15 = some (dest c.conn c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r15_15
  let t17 := advanceRegister c.base 16 t16 .x13 (BitVec.ofNat 64 c.q.message.total)
  obtain ⟨h16,l17⟩ := l16.load (j := 17) (word := BitVec.ofNat 64 c.q.message.total) (ptr := c.frameBase) (a := (c.frameBase+32)) e
    (.Regidx 2) (.Regidx 13) 32 .x13 (fun v => v) rfl (.stack 32 (.inr (.inr (.inr rfl))))
    (aligned e 32 (by decide)) rfl (read_x2 _ _ ((prepare_read (by decide)).trans r16_2))
    ((sameMem p h.mem _ _).trans len) put13 rfl (by decide) rfl
  have edge16 : Recorded c (event c.base 16 (some ((c.frameBase+32),8))) t16 t17 := by
    apply h16.recorded
    change event c.base 16 ((t16.regs.get? .x2).map (fun x => (x + 32#64,8))) = _
    rw [r16_2]; rfl
  have r17_13 : t17.regs.get? .x13 = some (BitVec.ofNat 64 c.q.message.total) := advance_known _ _ _ _ _ (by decide)
  have r17_2 : t17.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r16_2
  have r17_10 : t17.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r16_10
  have r17_15 : t17.regs.get? .x15 = some (dest c.conn c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r16_15
  have r17_11 : t17.regs.get? .x11 = some (c.frameBase+40) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r16_11
  let t18 := advanceRegister c.base 17 t17 .x12 (0#64)
  have ex17 := Observed.RISCV64.execute_addi (prepared c.base 17 t17) _ (.Regidx 0) (.Regidx 12) 0#12 (0#64)
    (by rfl) (put12 _ _)
  have sum17 : (0#64) + sign_extend (m := 64) (0#12) = (0#64) := BitVec.add_zero _
  rw [sum17] at ex17
  obtain ⟨h17,l18⟩ := l17.writeReg (j := 18) e .x12 (0#64) rfl (by decide) rfl ex17
  have edge17 : Recorded c (event c.base 17) t17 t18 := h17.recorded rfl
  have r18_12 : t18.regs.get? .x12 = some (0#64) := advance_known _ _ _ _ _ (by decide)
  have r18_2 : t18.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_2
  have r18_10 : t18.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_10
  have r18_15 : t18.regs.get? .x15 = some (dest c.conn c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_15
  have r18_11 : t18.regs.get? .x11 = some (c.frameBase+40) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_11
  have r18_13 : t18.regs.get? .x13 = some (BitVec.ofNat 64 c.q.message.total) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_13
  exact ⟨t18,edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (.done _))))))),l18,h.mem,altered e,r18_2,r18_10,r18_11,r18_12,r18_13,r18_15⟩

end Libp2p.ConnOut.RISCV64
