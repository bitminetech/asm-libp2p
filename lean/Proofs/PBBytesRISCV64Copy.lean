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
theorem runcopyStep (e : Boundary c p s) {a d v : Word} {x : Byte}
    (h : Held c p s t 27 a d v) (dw : c.payload d) (nz : v ≠ 0)
    (ar : Source c a) (byte : (p.view s).byteAt a = x) :
    ∃ u, Segment c.base c.caller t (copyStep c a d) u ∧
      Held c p s u 27 (a+1) (d+1) (v - 1) ∧ u.mem = (writeByte p t d x).mem := by
  let t27 := t
  have l27 := h.live
  have ex27 := branch27 e l27 h.val
  dsimp only at ex27
  erw [if_neg nz] at ex27
  let t28 := proceed c.base 27 t27
  obtain ⟨h27,l28⟩ := l27.fall (j:=28) e rfl ex27
  have edge27 : Recorded c (event c.base 27) t27 t28 := h27.recorded rfl
  have at28_11 : t28.regs.get? .x11 = some (a) := by
    simp (disch := decide) only [t28,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.src
  let t29 := advanceRegister c.base 28 t28 .x16 (x.setWidth 64)
  obtain ⟨edge28,l29⟩ := byteRead e l28 ar byte at28_11 h.delta
  have at29_16 : t29.regs.get? .x16 = some (x.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  have at29_14 : t29.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t29,t28,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.cur
  let t30 := stored c p 29 t29 d ((x.setWidth 64).truncate 8)
  obtain ⟨h29,l30⟩ := byteWrite (j:=30) (v:=(x.setWidth 64)) e l29 dw at29_14 (.Regidx 16) (reg16 _ _ ((prepare_read (by decide)).trans at29_16)) rfl rfl h.delta
  have edge29 : Recorded c (event c.base 29 (some (d,1))) t29 t30 := by
    apply h29.recorded
    change event c.base 29 ((t29.regs.get? .x14).map (fun x => (x + 0#64,1))) = _
    rw [at29_14]; simp
  have at30_11 : t30.regs.get? .x11 = some (a) := by
    simp (disch := decide) only [t30,t29,advance_other,proceeded,redirected,stored_other,store_other]
    exact at28_11
  have ex30 := Observed.RISCV64.execute_addi (prepared c.base 30 t30) _ (.Regidx 11) (.Regidx 11) (1) (a) (reg11 _ _ ((prepare_read (by decide)).trans at30_11)) (put11 _ _)
  let t31 := advanceRegister c.base 30 t30 .x11 (a+1)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x11 (a+1) rfl (by decide) rfl ex30
  have edge30 : Recorded c (event c.base 30) t30 t31 := h30.recorded rfl
  have at31_11 : t31.regs.get? .x11 = some (a+1) := advance_known _ _ _ _ _ (by decide)
  have at31_14 : t31.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t31,t30,advance_other,proceeded,redirected,stored_other,store_other]
    exact at29_14
  have ex31 := Observed.RISCV64.execute_addi (prepared c.base 31 t31) _ (.Regidx 14) (.Regidx 14) (1) (d) (reg14 _ _ ((prepare_read (by decide)).trans at31_14)) (put14 _ _)
  let t32 := advanceRegister c.base 31 t31 .x14 (d+1)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x14 (d+1) rfl (by decide) rfl ex31
  have edge31 : Recorded c (event c.base 31) t31 t32 := h31.recorded rfl
  have at32_14 : t32.regs.get? .x14 = some (d+1) := advance_known _ _ _ _ _ (by decide)
  have at32_15 : t32.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [t32,t31,t30,t29,t28,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.val
  have ex32 := Observed.RISCV64.execute_addi (prepared c.base 32 t32) _ (.Regidx 15) (.Regidx 15) (-1) (v) (reg15 _ _ ((prepare_read (by decide)).trans at32_15)) (put15 _ _)
  have dec : v + sign_extend (m:=64) (-1#12) = v - 1 := by rw [BitVec.sub_eq_add_neg];rfl
  erw [dec] at ex32
  let t33 := advanceRegister c.base 32 t32 .x15 (v - 1)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x15 (v - 1) rfl (by decide) rfl ex32
  have edge32 : Recorded c (event c.base 32) t32 t33 := h32.recorded rfl
  have at33_15 : t33.regs.get? .x15 = some (v - 1) := advance_known _ _ _ _ _ (by decide)
  let t27 := redirect c.base 33 27 t33
  obtain ⟨h33,l27⟩ := l33.taken (j:=27) e (jump33 e l33)
  have edge33 : Recorded c (event c.base 33) t33 t27 := h33.recorded rfl
  have at27_10 : t27.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t27,t33,t32,t31,t30,t29,t28,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.request
  have at27_11 : t27.regs.get? .x11 = some (a+1) := by
    simp (disch := decide) only [t27,t33,t32,advance_other,proceeded,redirected,stored_other,store_other]
    exact at31_11
  have at27_12 : t27.regs.get? .x12 = some (c.dst) := by
    simp (disch := decide) only [t27,t33,t32,t31,t30,t29,t28,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.dest
  have at27_13 : t27.regs.get? .x13 = some (c.output) := by
    simp (disch := decide) only [t27,t33,t32,t31,t30,t29,t28,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.output
  have at27_14 : t27.regs.get? .x14 = some (d+1) := by
    simp (disch := decide) only [t27,t33,advance_other,proceeded,redirected,stored_other,store_other]
    exact at32_14
  have at27_15 : t27.regs.get? .x15 = some (v - 1) := by
    simp (disch := decide) only [t27,advance_other,proceeded,redirected,stored_other,store_other]
    exact at33_15
  have at27_17 : t27.regs.get? .x17 = some (128#64) := by
    simp (disch := decide) only [t27,t33,t32,t31,t30,t29,t28,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.limit
  have mem : t27.mem = (writeByte p t d x).mem := by
    change (writeByte p t d ((x.setWidth 64).truncate 8)).mem = _
    simp
  exact ⟨t27,edge27 (edge28 (edge29 (edge30 (edge31 (edge32 (edge33 (.done _))))))),⟨l27,at27_10,at27_11,at27_12,at27_13,at27_14,at27_15,at27_17,(h.delta.byte (.inr dw) x).same mem⟩,mem⟩


end Libp2p.PBBytes.RISCV64
