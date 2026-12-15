import Proofs.PBBytesRISCV64Frame
noncomputable section
namespace Libp2p.PBBytes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open VarintLength.RISCV64 (patchByte)
open MsPut.RISCV64 (writeByte)
theorem runlast0 (e : Boundary c p s) {a d v : Word}
    (h : Held c p s t 9 a d v) (dw : c.payload d) (br : v.toNat < 128) :
    ∃ u, Segment c.base c.caller t (last0 c d) u ∧
      Held c p s u 17 a (d+1) v ∧ u.mem = (writeByte p t d (v.truncate 8)).mem := by
  let t9 := t
  have l9 := h.live
  have ex9 := branch9 e l9 h.val h.limit
  have test : v.toNat < (128#64).toNat := br
  dsimp only at ex9
  erw [if_pos test] at ex9
  let t15 := redirect c.base 9 15 t9
  obtain ⟨h9,l15⟩ := l9.taken (j:=15) e ex9
  have edge9 : Recorded c (event c.base 9) t9 t15 := h9.recorded rfl
  have at15_14 : t15.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t15,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.cur
  have at15_15 : t15.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [t15,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.val
  let t16 := stored c p 15 t15 d ((v).truncate 8)
  obtain ⟨h15,l16⟩ := byteWrite (j:=16) (v:=(v)) e l15 dw at15_14 (.Regidx 15) (reg15 _ _ ((prepare_read (by decide)).trans at15_15)) rfl rfl h.delta
  have edge15 : Recorded c (event c.base 15 (some (d,1))) t15 t16 := by
    apply h15.recorded
    change event c.base 15 ((t15.regs.get? .x14).map (fun x => (x + 0#64,1))) = _
    rw [at15_14]; simp
  have at16_14 : t16.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t16,advance_other,proceeded,redirected,stored_other,store_other]
    exact at15_14
  have ex16 := Observed.RISCV64.execute_addi (prepared c.base 16 t16) _ (.Regidx 14) (.Regidx 14) (1) (d) (reg14 _ _ ((prepare_read (by decide)).trans at16_14)) (put14 _ _)
  let t17 := advanceRegister c.base 16 t16 .x14 (d+1)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x14 (d+1) rfl (by decide) rfl ex16
  have edge16 : Recorded c (event c.base 16) t16 t17 := h16.recorded rfl
  have at17_14 : t17.regs.get? .x14 = some (d+1) := advance_known _ _ _ _ _ (by decide)
  have at17_10 : t17.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t17,t16,t15,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.request
  have at17_11 : t17.regs.get? .x11 = some (a) := by
    simp (disch := decide) only [t17,t16,t15,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.src
  have at17_12 : t17.regs.get? .x12 = some (c.dst) := by
    simp (disch := decide) only [t17,t16,t15,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.dest
  have at17_13 : t17.regs.get? .x13 = some (c.output) := by
    simp (disch := decide) only [t17,t16,t15,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.output
  have at17_15 : t17.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [t17,t16,advance_other,proceeded,redirected,stored_other,store_other]
    exact at15_15
  have at17_17 : t17.regs.get? .x17 = some (128#64) := by
    simp (disch := decide) only [t17,t16,t15,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.limit
  exact ⟨t17,edge9 (edge15 (edge16 (.done _))),⟨l17,at17_10,at17_11,at17_12,at17_13,at17_14,at17_15,at17_17,h.delta.byte (.inr dw) (v.truncate 8)⟩,rfl⟩

theorem runlast1 (e : Boundary c p s) {a d v : Word}
    (h : Held c p s t 18 a d v) (dw : c.payload d) (br : v.toNat < 128) :
    ∃ u, Segment c.base c.caller t (last1 c d) u ∧
      Held c p s u 26 a (d+1) v ∧ u.mem = (writeByte p t d (v.truncate 8)).mem := by
  let t18 := t
  have l18 := h.live
  have ex18 := branch18 e l18 h.val h.limit
  have test : v.toNat < (128#64).toNat := br
  dsimp only at ex18
  erw [if_pos test] at ex18
  let t24 := redirect c.base 18 24 t18
  obtain ⟨h18,l24⟩ := l18.taken (j:=24) e ex18
  have edge18 : Recorded c (event c.base 18) t18 t24 := h18.recorded rfl
  have at24_14 : t24.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t24,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.cur
  have at24_15 : t24.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [t24,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.val
  let t25 := stored c p 24 t24 d ((v).truncate 8)
  obtain ⟨h24,l25⟩ := byteWrite (j:=25) (v:=(v)) e l24 dw at24_14 (.Regidx 15) (reg15 _ _ ((prepare_read (by decide)).trans at24_15)) rfl rfl h.delta
  have edge24 : Recorded c (event c.base 24 (some (d,1))) t24 t25 := by
    apply h24.recorded
    change event c.base 24 ((t24.regs.get? .x14).map (fun x => (x + 0#64,1))) = _
    rw [at24_14]; simp
  have at25_14 : t25.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t25,advance_other,proceeded,redirected,stored_other,store_other]
    exact at24_14
  have ex25 := Observed.RISCV64.execute_addi (prepared c.base 25 t25) _ (.Regidx 14) (.Regidx 14) (1) (d) (reg14 _ _ ((prepare_read (by decide)).trans at25_14)) (put14 _ _)
  let t26 := advanceRegister c.base 25 t25 .x14 (d+1)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x14 (d+1) rfl (by decide) rfl ex25
  have edge25 : Recorded c (event c.base 25) t25 t26 := h25.recorded rfl
  have at26_14 : t26.regs.get? .x14 = some (d+1) := advance_known _ _ _ _ _ (by decide)
  have at26_10 : t26.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t26,t25,t24,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.request
  have at26_11 : t26.regs.get? .x11 = some (a) := by
    simp (disch := decide) only [t26,t25,t24,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.src
  have at26_12 : t26.regs.get? .x12 = some (c.dst) := by
    simp (disch := decide) only [t26,t25,t24,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.dest
  have at26_13 : t26.regs.get? .x13 = some (c.output) := by
    simp (disch := decide) only [t26,t25,t24,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.output
  have at26_15 : t26.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [t26,t25,advance_other,proceeded,redirected,stored_other,store_other]
    exact at24_15
  have at26_17 : t26.regs.get? .x17 = some (128#64) := by
    simp (disch := decide) only [t26,t25,t24,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.limit
  exact ⟨t26,edge18 (edge24 (edge25 (.done _))),⟨l26,at26_10,at26_11,at26_12,at26_13,at26_14,at26_15,at26_17,h.delta.byte (.inr dw) (v.truncate 8)⟩,rfl⟩


end Libp2p.PBBytes.RISCV64
