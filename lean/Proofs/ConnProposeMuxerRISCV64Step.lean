import Proofs.ConnProposeMuxerRISCV64Byte

noncomputable section
namespace Libp2p.ConnProposeMuxer.RISCV64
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

theorem step (e : Boundary c p s) (f : fits c.q) (h : Loop c p s t m i) (hi : i < 34) :
    ∃ u, Segment c.base c.caller t
      [event c.base 19,event c.base 20,event c.base 21 (some (address c.src i,1)),
       event c.base 22,event c.base 23 (some (address c.dst i,1)),
       event c.base 24,event c.base 25] u ∧
    Loop c p s u (writeByte p m (address c.dst i) (payload c.q i)) (i+1) := by
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 34 := by
    intro eq
    have same := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : 34 < 2^64)] at same
    omega
  have ex := branch19 e h.live h.idx h.len
  simp only [if_neg ne] at ex
  let t20 := proceed c.base 19 t
  obtain ⟨h19,l20⟩ := h.live.fall (j := 20) e rfl ex
  have edge19 : Recorded c (event c.base 19) t t20 := h19.recorded rfl
  have r20_11 : t20.regs.get? .x11 = some c.src := (proceeded _ _ _ _ (by decide) (by decide)).trans h.src
  have r20_12 : t20.regs.get? .x12 = some (BitVec.ofNat 64 i) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.idx
  have r20_13 : t20.regs.get? .x13 = some (BitVec.ofNat 64 34) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.len
  have r20_15 : t20.regs.get? .x15 = some c.dst := (proceeded _ _ _ _ (by decide) (by decide)).trans h.dst
  let t21 := advanceRegister c.base 20 t20 .x17 (address c.src i)
  have ex20 := Observed.RISCV64.execute_add (prepared c.base 20 t20) _ (.Regidx 12) (.Regidx 11) (.Regidx 17)
    c.src (BitVec.ofNat 64 i) (reg11 _ _ ((prepare_read (by decide)).trans r20_11)) (reg12 _ _ ((prepare_read (by decide)).trans r20_12)) (put17 _ _)
  obtain ⟨h20,l21⟩ := l20.writeReg (j := 21) e .x17 (address c.src i) rfl (by decide) rfl ex20
  have edge20 : Recorded c (event c.base 20) t20 t21 := h20.recorded rfl
  have r21_17 : t21.regs.get? .x17 = some (address c.src i) := advance_known _ _ _ _ _ (by decide)
  have r21_11 : t21.regs.get? .x11 = some c.src := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r20_11
  have r21_12 : t21.regs.get? .x12 = some (BitVec.ofNat 64 i) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r20_12
  have r21_13 : t21.regs.get? .x13 = some (BitVec.ofNat 64 34) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r20_13
  have r21_15 : t21.regs.get? .x15 = some c.dst := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r20_15
  let t22 := advanceRegister c.base 21 t21 .x17 ((payload c.q i).setWidth 64)
  obtain ⟨edge21,l22⟩ := byteRead e l21 hi r21_17 (h.diff.same h.mem)
  have r22_17 : t22.regs.get? .x17 = some ((payload c.q i).setWidth 64) := advance_known _ _ _ _ _ (by decide)
  have r22_11 : t22.regs.get? .x11 = some c.src := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_11
  have r22_12 : t22.regs.get? .x12 = some (BitVec.ofNat 64 i) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_12
  have r22_13 : t22.regs.get? .x13 = some (BitVec.ofNat 64 34) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_13
  have r22_15 : t22.regs.get? .x15 = some c.dst := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r21_15
  let t23 := advanceRegister c.base 22 t22 .x16 (address c.dst i)
  have ex22 := Observed.RISCV64.execute_add (prepared c.base 22 t22) _ (.Regidx 12) (.Regidx 15) (.Regidx 16)
    c.dst (BitVec.ofNat 64 i) (reg15 _ _ ((prepare_read (by decide)).trans r22_15)) (reg12 _ _ ((prepare_read (by decide)).trans r22_12)) (put16 _ _)
  obtain ⟨h22,l23⟩ := l22.writeReg (j := 23) e .x16 (address c.dst i) rfl (by decide) rfl ex22
  have edge22 : Recorded c (event c.base 22) t22 t23 := h22.recorded rfl
  have r23_16 : t23.regs.get? .x16 = some (address c.dst i) := advance_known _ _ _ _ _ (by decide)
  have r23_11 : t23.regs.get? .x11 = some c.src := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r22_11
  have r23_12 : t23.regs.get? .x12 = some (BitVec.ofNat 64 i) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r22_12
  have r23_13 : t23.regs.get? .x13 = some (BitVec.ofNat 64 34) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r22_13
  have r23_15 : t23.regs.get? .x15 = some c.dst := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r22_15
  have r23_17 : t23.regs.get? .x17 = some ((payload c.q i).setWidth 64) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r22_17
  have target : fits c.q ∧ ∃ j < 34, address c.dst i = address c.dst j := ⟨f,i,hi,rfl⟩
  let t24 := stored c p t23 (address c.dst i) (payload c.q i)
  obtain ⟨edge23,l24⟩ := byteWrite e l23 target r23_16 (v := payload c.q i) r23_17 (h.diff.same h.mem)
  have r24_11 : t24.regs.get? .x11 = some c.src := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r23_11
  have r24_12 : t24.regs.get? .x12 = some (BitVec.ofNat 64 i) := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r23_12
  have r24_13 : t24.regs.get? .x13 = some (BitVec.ofNat 64 34) := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r23_13
  have r24_15 : t24.regs.get? .x15 = some c.dst := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r23_15
  let t25 := advanceRegister c.base 24 t24 .x12 (BitVec.ofNat 64 (i+1))
  have ex24 := Observed.RISCV64.execute_addi (prepared c.base 24 t24) _ (.Regidx 12) (.Regidx 12) 1#12 (BitVec.ofNat 64 i)
    (reg12 _ _ ((prepare_read (by decide)).trans r24_12)) (put12 _ _)
  have sum24 : (BitVec.ofNat 64 i) + sign_extend (m := 64) (1#12) = (BitVec.ofNat 64 (i+1)) := by rw [BitVec.ofNat_add]; rfl
  rw [sum24] at ex24
  obtain ⟨h24,l25⟩ := l24.writeReg (j := 25) e .x12 (BitVec.ofNat 64 (i+1)) rfl (by decide) rfl ex24
  have edge24 : Recorded c (event c.base 24) t24 t25 := h24.recorded rfl
  have r25_12 : t25.regs.get? .x12 = some (BitVec.ofNat 64 (i+1)) := advance_known _ _ _ _ _ (by decide)
  have r25_11 : t25.regs.get? .x11 = some c.src := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_11
  have r25_13 : t25.regs.get? .x13 = some (BitVec.ofNat 64 34) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_13
  have r25_15 : t25.regs.get? .x15 = some c.dst := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_15
  let t26 := redirect c.base 25 19 t25
  obtain ⟨h25,l26⟩ := l25.taken (j := 19) e (branch25 e l25)
  have edge25 : Recorded c (event c.base 25) t25 t26 := h25.recorded rfl
  refine ⟨t26,edge19 (edge20 (edge21 (edge22 (edge23 (edge24 (edge25 (.done _))))))),l26,?_,h.diff.byte (.inr target) _,?_,?_,?_,?_⟩
  · exact byte_congr (p := p) (a := address c.dst i) (v := payload c.q i) h.mem
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r25_11
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r25_12
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r25_13
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r25_15

end Libp2p.ConnProposeMuxer.RISCV64
