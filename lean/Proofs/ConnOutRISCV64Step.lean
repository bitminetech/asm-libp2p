import Proofs.ConnOutRISCV64Byte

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


open MsPut.RISCV64 (writeByte byte_congr)
variable {m : Machine} {i : Nat}

theorem step (e : Boundary c p s) (f : fits c.q) (h : Loop c p s t m i) (hi : i < c.q.message.total) :
    ∃ u, Segment c.base c.caller t
      [event c.base 18,event c.base 19,event c.base 20 (some (address (c.frameBase+40) i,1)),
       event c.base 21,event c.base 22 (some (address (dest c.conn c.q) i,1)),
       event c.base 23,event c.base 24] u ∧
    Loop c p s u (writeByte p m (address (dest c.conn c.q) i) (payload c.q i)) (i+1) := by
  have bound := (size e.valid).2
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 c.q.message.total := by
    intro eq
    have same := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : c.q.message.total < 2^64)] at same
    omega
  have ex := branch18 e h.live h.idx h.len
  simp only [if_neg ne] at ex
  let t19 := proceed c.base 18 t
  obtain ⟨h18,l19⟩ := h.live.fall (j := 19) e rfl ex
  have edge18 : Recorded c (event c.base 18) t t19 := h18.recorded rfl
  have r19_2 : t19.regs.get? .x2 = some (c.frameBase) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.sp
  have r19_10 : t19.regs.get? .x10 = some (status c.q) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.code
  have r19_11 : t19.regs.get? .x11 = some (c.frameBase+40) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.src
  have r19_12 : t19.regs.get? .x12 = some (BitVec.ofNat 64 i) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.idx
  have r19_13 : t19.regs.get? .x13 = some (BitVec.ofNat 64 c.q.message.total) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.len
  have r19_15 : t19.regs.get? .x15 = some (dest c.conn c.q) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.dst
  let t20 := advanceRegister c.base 19 t19 .x17 (address (c.frameBase+40) i)
  have ex19 := Observed.RISCV64.execute_add (prepared c.base 19 t19) _ (.Regidx 12) (.Regidx 11) (.Regidx 17)
    (c.frameBase+40) (BitVec.ofNat 64 i) (reg11 _ _ ((prepare_read (by decide)).trans r19_11)) (reg12 _ _ ((prepare_read (by decide)).trans r19_12)) (put17 _ _)
  obtain ⟨h19,l20⟩ := l19.writeReg (j := 20) e .x17 (address (c.frameBase+40) i) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t19 t20 := h19.recorded rfl
  have r20_17 : t20.regs.get? .x17 = some (address (c.frameBase+40) i) := advance_known _ _ _ _ _ (by decide)
  have r20_2 : t20.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_2
  have r20_10 : t20.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_10
  have r20_11 : t20.regs.get? .x11 = some (c.frameBase+40) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_11
  have r20_12 : t20.regs.get? .x12 = some (BitVec.ofNat 64 i) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_12
  have r20_13 : t20.regs.get? .x13 = some (BitVec.ofNat 64 c.q.message.total) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_13
  have r20_15 : t20.regs.get? .x15 = some (dest c.conn c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_15
  let t21 := advanceRegister c.base 20 t20 .x17 ((payload c.q i).setWidth 64)
  obtain ⟨edge20,l21⟩ := byteRead e l20 hi r20_17 (h.diff.same h.mem)
  have r21_17 : t21.regs.get? .x17 = some ((payload c.q i).setWidth 64) := advance_known _ _ _ _ _ (by decide)
  have r21_2 : t21.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r20_2
  have r21_10 : t21.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r20_10
  have r21_11 : t21.regs.get? .x11 = some (c.frameBase+40) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r20_11
  have r21_12 : t21.regs.get? .x12 = some (BitVec.ofNat 64 i) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r20_12
  have r21_13 : t21.regs.get? .x13 = some (BitVec.ofNat 64 c.q.message.total) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r20_13
  have r21_15 : t21.regs.get? .x15 = some (dest c.conn c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r20_15
  let t22 := advanceRegister c.base 21 t21 .x16 (address (dest c.conn c.q) i)
  have ex21 := Observed.RISCV64.execute_add (prepared c.base 21 t21) _ (.Regidx 12) (.Regidx 15) (.Regidx 16)
    (dest c.conn c.q) (BitVec.ofNat 64 i) (reg15 _ _ ((prepare_read (by decide)).trans r21_15)) (reg12 _ _ ((prepare_read (by decide)).trans r21_12)) (put16 _ _)
  obtain ⟨h21,l22⟩ := l21.writeReg (j := 22) e .x16 (address (dest c.conn c.q) i) rfl (by decide) rfl ex21
  have edge21 : Recorded c (event c.base 21) t21 t22 := h21.recorded rfl
  have r22_16 : t22.regs.get? .x16 = some (address (dest c.conn c.q) i) := advance_known _ _ _ _ _ (by decide)
  have r22_2 : t22.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_2
  have r22_10 : t22.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_10
  have r22_11 : t22.regs.get? .x11 = some (c.frameBase+40) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_11
  have r22_12 : t22.regs.get? .x12 = some (BitVec.ofNat 64 i) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_12
  have r22_13 : t22.regs.get? .x13 = some (BitVec.ofNat 64 c.q.message.total) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_13
  have r22_15 : t22.regs.get? .x15 = some (dest c.conn c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_15
  have r22_17 : t22.regs.get? .x17 = some ((payload c.q i).setWidth 64) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_17
  have target : edits c (address (dest c.conn c.q) i) := .inr ⟨f,.inr (.inr (atAddr _ hi))⟩
  let t23 := stored c p t22 (address (dest c.conn c.q) i) (payload c.q i)
  obtain ⟨edge22,l23⟩ := byteWrite e l22 target r22_16 (v := payload c.q i) r22_17 (h.diff.same h.mem)
  have r23_2 : t23.regs.get? .x2 = some (c.frameBase) := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r22_2
  have r23_10 : t23.regs.get? .x10 = some (status c.q) := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r22_10
  have r23_11 : t23.regs.get? .x11 = some (c.frameBase+40) := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r22_11
  have r23_12 : t23.regs.get? .x12 = some (BitVec.ofNat 64 i) := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r22_12
  have r23_13 : t23.regs.get? .x13 = some (BitVec.ofNat 64 c.q.message.total) := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r22_13
  have r23_15 : t23.regs.get? .x15 = some (dest c.conn c.q) := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r22_15
  let t24 := advanceRegister c.base 23 t23 .x12 (BitVec.ofNat 64 (i+1))
  have ex23 := Observed.RISCV64.execute_addi (prepared c.base 23 t23) _ (.Regidx 12) (.Regidx 12) 1#12 (BitVec.ofNat 64 i)
    (reg12 _ _ ((prepare_read (by decide)).trans r23_12)) (put12 _ _)
  have sum23 : (BitVec.ofNat 64 i) + sign_extend (m := 64) (1#12) = (BitVec.ofNat 64 (i+1)) := by rw [BitVec.ofNat_add]; rfl
  rw [sum23] at ex23
  obtain ⟨h23,l24⟩ := l23.writeReg (j := 24) e .x12 (BitVec.ofNat 64 (i+1)) rfl (by decide) rfl ex23
  have edge23 : Recorded c (event c.base 23) t23 t24 := h23.recorded rfl
  have r24_12 : t24.regs.get? .x12 = some (BitVec.ofNat 64 (i+1)) := advance_known _ _ _ _ _ (by decide)
  have r24_2 : t24.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_2
  have r24_10 : t24.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_10
  have r24_11 : t24.regs.get? .x11 = some (c.frameBase+40) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_11
  have r24_13 : t24.regs.get? .x13 = some (BitVec.ofNat 64 c.q.message.total) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_13
  have r24_15 : t24.regs.get? .x15 = some (dest c.conn c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_15
  let t25 := redirect c.base 24 18 t24
  obtain ⟨h24,l25⟩ := l24.taken (j := 18) e (branch24 e l24)
  have edge24 : Recorded c (event c.base 24) t24 t25 := h24.recorded rfl
  refine ⟨t25,edge18 (edge19 (edge20 (edge21 (edge22 (edge23 (edge24 (.done _))))))),l25,?_,h.diff.byte target _,?_,?_,?_,?_,?_,?_⟩
  · exact byte_congr (p := p) (a := address (dest c.conn c.q) i) (v := payload c.q i) h.mem
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r24_2
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r24_10
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r24_11
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r24_12
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r24_13
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r24_15

end Libp2p.ConnOut.RISCV64
