import Proofs.OnConnectedRISCV64Byte

noncomputable section
namespace Libp2p.OnConnected.RISCV64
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

theorem step (e : Boundary c p s) (f : commit c.q) (h : Loop c p s t m i) (hi : i < 28) :
    ∃ u, Segment c.base c.caller t
      [event c.base 34,event c.base 35,event c.base 36 (some (address c.src i,1)),
       event c.base 37,event c.base 38 (some (address c.dst i,1)),
       event c.base 39,event c.base 40] u ∧
    Loop c p s u (writeByte p m (address c.dst i) (payload c.q i)) (i+1) := by
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 28 := by
    intro eq
    have same := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : 28 < 2^64)] at same
    omega
  have ex := branch34 e h.live h.idx h.len
  simp only [if_neg ne] at ex
  let t35 := proceed c.base 34 t
  obtain ⟨h34,l35⟩ := h.live.fall (j := 35) e rfl ex
  have edge34 : Recorded c (event c.base 34) t t35 := h34.recorded rfl
  have r35_11 : t35.regs.get? .x11 = some c.src := (proceeded _ _ _ _ (by decide) (by decide)).trans h.src
  have r35_12 : t35.regs.get? .x12 = some (BitVec.ofNat 64 i) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.idx
  have r35_13 : t35.regs.get? .x13 = some (BitVec.ofNat 64 28) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.len
  have r35_15 : t35.regs.get? .x15 = some c.dst := (proceeded _ _ _ _ (by decide) (by decide)).trans h.dst
  let t36 := advanceRegister c.base 35 t35 .x17 (address c.src i)
  have ex35 := Observed.RISCV64.execute_add (prepared c.base 35 t35) _ (.Regidx 12) (.Regidx 11) (.Regidx 17)
    c.src (BitVec.ofNat 64 i) (reg11 _ _ ((prepare_read (by decide)).trans r35_11)) (reg12 _ _ ((prepare_read (by decide)).trans r35_12)) (put17 _ _)
  obtain ⟨h35,l36⟩ := l35.writeReg (j := 36) e .x17 (address c.src i) rfl (by decide) rfl ex35
  have edge35 : Recorded c (event c.base 35) t35 t36 := h35.recorded rfl
  have r36_17 : t36.regs.get? .x17 = some (address c.src i) := advance_known _ _ _ _ _ (by decide)
  have r36_11 : t36.regs.get? .x11 = some c.src := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_11
  have r36_12 : t36.regs.get? .x12 = some (BitVec.ofNat 64 i) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_12
  have r36_13 : t36.regs.get? .x13 = some (BitVec.ofNat 64 28) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_13
  have r36_15 : t36.regs.get? .x15 = some c.dst := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_15
  let t37 := advanceRegister c.base 36 t36 .x17 ((payload c.q i).setWidth 64)
  obtain ⟨edge36,l37⟩ := byteRead e f l36 hi r36_17 (h.diff.same h.mem)
  have r37_17 : t37.regs.get? .x17 = some ((payload c.q i).setWidth 64) := advance_known _ _ _ _ _ (by decide)
  have r37_11 : t37.regs.get? .x11 = some c.src := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r36_11
  have r37_12 : t37.regs.get? .x12 = some (BitVec.ofNat 64 i) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r36_12
  have r37_13 : t37.regs.get? .x13 = some (BitVec.ofNat 64 28) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r36_13
  have r37_15 : t37.regs.get? .x15 = some c.dst := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r36_15
  let t38 := advanceRegister c.base 37 t37 .x16 (address c.dst i)
  have ex37 := Observed.RISCV64.execute_add (prepared c.base 37 t37) _ (.Regidx 12) (.Regidx 15) (.Regidx 16)
    c.dst (BitVec.ofNat 64 i) (reg15 _ _ ((prepare_read (by decide)).trans r37_15)) (reg12 _ _ ((prepare_read (by decide)).trans r37_12)) (put16 _ _)
  obtain ⟨h37,l38⟩ := l37.writeReg (j := 38) e .x16 (address c.dst i) rfl (by decide) rfl ex37
  have edge37 : Recorded c (event c.base 37) t37 t38 := h37.recorded rfl
  have r38_16 : t38.regs.get? .x16 = some (address c.dst i) := advance_known _ _ _ _ _ (by decide)
  have r38_11 : t38.regs.get? .x11 = some c.src := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r37_11
  have r38_12 : t38.regs.get? .x12 = some (BitVec.ofNat 64 i) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r37_12
  have r38_13 : t38.regs.get? .x13 = some (BitVec.ofNat 64 28) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r37_13
  have r38_15 : t38.regs.get? .x15 = some c.dst := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r37_15
  have r38_17 : t38.regs.get? .x17 = some ((payload c.q i).setWidth 64) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r37_17
  have target : commit c.q ∧ ∃ j < 28, address c.dst i = address c.dst j := ⟨f,i,hi,rfl⟩
  let t39 := stored c p t38 (address c.dst i) (payload c.q i)
  obtain ⟨edge38,l39⟩ := byteWrite e l38 target r38_16 (v := payload c.q i) r38_17 (h.diff.same h.mem)
  have r39_11 : t39.regs.get? .x11 = some c.src := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r38_11
  have r39_12 : t39.regs.get? .x12 = some (BitVec.ofNat 64 i) := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r38_12
  have r39_13 : t39.regs.get? .x13 = some (BitVec.ofNat 64 28) := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r38_13
  have r39_15 : t39.regs.get? .x15 = some c.dst := (afterStore _ _ _ _ _ _ (by decide) (by decide)).trans r38_15
  let t40 := advanceRegister c.base 39 t39 .x12 (BitVec.ofNat 64 (i+1))
  have ex39 := Observed.RISCV64.execute_addi (prepared c.base 39 t39) _ (.Regidx 12) (.Regidx 12) 1#12 (BitVec.ofNat 64 i)
    (reg12 _ _ ((prepare_read (by decide)).trans r39_12)) (put12 _ _)
  have sum39 : (BitVec.ofNat 64 i) + sign_extend (m := 64) (1#12) = (BitVec.ofNat 64 (i+1)) := by rw [BitVec.ofNat_add]; rfl
  rw [sum39] at ex39
  obtain ⟨h39,l40⟩ := l39.writeReg (j := 40) e .x12 (BitVec.ofNat 64 (i+1)) rfl (by decide) rfl ex39
  have edge39 : Recorded c (event c.base 39) t39 t40 := h39.recorded rfl
  have r40_12 : t40.regs.get? .x12 = some (BitVec.ofNat 64 (i+1)) := advance_known _ _ _ _ _ (by decide)
  have r40_11 : t40.regs.get? .x11 = some c.src := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r39_11
  have r40_13 : t40.regs.get? .x13 = some (BitVec.ofNat 64 28) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r39_13
  have r40_15 : t40.regs.get? .x15 = some c.dst := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r39_15
  let t41 := redirect c.base 40 34 t40
  obtain ⟨h40,l41⟩ := l40.taken (j := 34) e (branch40 e l40)
  have edge40 : Recorded c (event c.base 40) t40 t41 := h40.recorded rfl
  refine ⟨t41,edge34 (edge35 (edge36 (edge37 (edge38 (edge39 (edge40 (.done _))))))),l41,?_,h.diff.byte (.inr target) _,?_,?_,?_,?_⟩
  · exact byte_congr (p := p) (a := address c.dst i) (v := payload c.q i) h.mem
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r40_11
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r40_12
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r40_13
  · exact (redirected _ _ _ _ _ (by decide) (by decide)).trans r40_15

end Libp2p.OnConnected.RISCV64
