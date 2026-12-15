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
theorem runmore0 (e : Boundary c p s) {a d v : Word}
    (h : Held c p s t 9 a d v) (dw : c.payload d) (br : ¬v.toNat < 128) :
    ∃ u, Segment c.base c.caller t (more0 c d) u ∧
      Held c p s u 9 a (d+1) (v >>> 7) ∧ u.mem = (writeByte p t d ((v ||| 128).truncate 8)).mem := by
  let t9 := t
  have l9 := h.live
  have ex9 := branch9 e l9 h.val h.limit
  have test : ¬v.toNat < (128#64).toNat := br
  dsimp only at ex9
  erw [if_neg test] at ex9
  let t10 := proceed c.base 9 t9
  obtain ⟨h9,l10⟩ := l9.fall (j:=10) e rfl ex9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have at10_15 : t10.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [t10,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.val
  have ex10 := BehaviourPenalty.RISCV64.execute_ori (prepared c.base 10 t10) _ (.Regidx 15) (.Regidx 16) (128) (v) (reg15 _ _ ((prepare_read (by decide)).trans at10_15)) (put16 _ _)
  let t11 := advanceRegister c.base 10 t10 .x16 (v ||| 128)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x16 (v ||| 128) rfl (by decide) rfl ex10
  have edge10 : Recorded c (event c.base 10) t10 t11 := h10.recorded rfl
  have at11_16 : t11.regs.get? .x16 = some (v ||| 128) := advance_known _ _ _ _ _ (by decide)
  have at11_14 : t11.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t11,t10,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.cur
  let t12 := stored c p 11 t11 d ((v ||| 128).truncate 8)
  obtain ⟨h11,l12⟩ := byteWrite (j:=12) (v:=(v ||| 128)) e l11 dw at11_14 (.Regidx 16) (reg16 _ _ ((prepare_read (by decide)).trans at11_16)) rfl rfl h.delta
  have edge11 : Recorded c (event c.base 11 (some (d,1))) t11 t12 := by
    apply h11.recorded
    change event c.base 11 ((t11.regs.get? .x14).map (fun x => (x + 0#64,1))) = _
    rw [at11_14]; simp
  have at12_14 : t12.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t12,advance_other,proceeded,redirected,stored_other,store_other]
    exact at11_14
  have ex12 := Observed.RISCV64.execute_addi (prepared c.base 12 t12) _ (.Regidx 14) (.Regidx 14) (1) (d) (reg14 _ _ ((prepare_read (by decide)).trans at12_14)) (put14 _ _)
  let t13 := advanceRegister c.base 12 t12 .x14 (d+1)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x14 (d+1) rfl (by decide) rfl ex12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  have at13_14 : t13.regs.get? .x14 = some (d+1) := advance_known _ _ _ _ _ (by decide)
  have at13_15 : t13.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [t13,t12,t11,advance_other,proceeded,redirected,stored_other,store_other]
    exact at10_15
  have ex13 := execute_srli (prepared c.base 13 t13) _ (.Regidx 15) (.Regidx 15) (v) (reg15 _ _ ((prepare_read (by decide)).trans at13_15)) (put15 _ _)
  let t14 := advanceRegister c.base 13 t13 .x15 (v >>> 7)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x15 (v >>> 7) rfl (by decide) rfl ex13
  have edge13 : Recorded c (event c.base 13) t13 t14 := h13.recorded rfl
  have at14_15 : t14.regs.get? .x15 = some (v >>> 7) := advance_known _ _ _ _ _ (by decide)
  let t9 := redirect c.base 14 9 t14
  obtain ⟨h14,l9⟩ := l14.taken (j:=9) e (jump14 e l14)
  have edge14 : Recorded c (event c.base 14) t14 t9 := h14.recorded rfl
  have at9_10 : t9.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t9,t14,t13,t12,t11,t10,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.request
  have at9_11 : t9.regs.get? .x11 = some (a) := by
    simp (disch := decide) only [t9,t14,t13,t12,t11,t10,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.src
  have at9_12 : t9.regs.get? .x12 = some (c.dst) := by
    simp (disch := decide) only [t9,t14,t13,t12,t11,t10,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.dest
  have at9_13 : t9.regs.get? .x13 = some (c.output) := by
    simp (disch := decide) only [t9,t14,t13,t12,t11,t10,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.output
  have at9_14 : t9.regs.get? .x14 = some (d+1) := by
    simp (disch := decide) only [t9,t14,advance_other,proceeded,redirected,stored_other,store_other]
    exact at13_14
  have at9_15 : t9.regs.get? .x15 = some (v >>> 7) := by
    simp (disch := decide) only [t9,advance_other,proceeded,redirected,stored_other,store_other]
    exact at14_15
  have at9_17 : t9.regs.get? .x17 = some (128#64) := by
    simp (disch := decide) only [t9,t14,t13,t12,t11,t10,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.limit
  exact ⟨t9,edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (.done _)))))),⟨l9,at9_10,at9_11,at9_12,at9_13,at9_14,at9_15,at9_17,h.delta.byte (.inr dw) ((v ||| 128).truncate 8)⟩,rfl⟩

theorem runmore1 (e : Boundary c p s) {a d v : Word}
    (h : Held c p s t 18 a d v) (dw : c.payload d) (br : ¬v.toNat < 128) :
    ∃ u, Segment c.base c.caller t (more1 c d) u ∧
      Held c p s u 18 a (d+1) (v >>> 7) ∧ u.mem = (writeByte p t d ((v ||| 128).truncate 8)).mem := by
  let t18 := t
  have l18 := h.live
  have ex18 := branch18 e l18 h.val h.limit
  have test : ¬v.toNat < (128#64).toNat := br
  dsimp only at ex18
  erw [if_neg test] at ex18
  let t19 := proceed c.base 18 t18
  obtain ⟨h18,l19⟩ := l18.fall (j:=19) e rfl ex18
  have edge18 : Recorded c (event c.base 18) t18 t19 := h18.recorded rfl
  have at19_15 : t19.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [t19,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.val
  have ex19 := BehaviourPenalty.RISCV64.execute_ori (prepared c.base 19 t19) _ (.Regidx 15) (.Regidx 16) (128) (v) (reg15 _ _ ((prepare_read (by decide)).trans at19_15)) (put16 _ _)
  let t20 := advanceRegister c.base 19 t19 .x16 (v ||| 128)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x16 (v ||| 128) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t19 t20 := h19.recorded rfl
  have at20_16 : t20.regs.get? .x16 = some (v ||| 128) := advance_known _ _ _ _ _ (by decide)
  have at20_14 : t20.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t20,t19,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.cur
  let t21 := stored c p 20 t20 d ((v ||| 128).truncate 8)
  obtain ⟨h20,l21⟩ := byteWrite (j:=21) (v:=(v ||| 128)) e l20 dw at20_14 (.Regidx 16) (reg16 _ _ ((prepare_read (by decide)).trans at20_16)) rfl rfl h.delta
  have edge20 : Recorded c (event c.base 20 (some (d,1))) t20 t21 := by
    apply h20.recorded
    change event c.base 20 ((t20.regs.get? .x14).map (fun x => (x + 0#64,1))) = _
    rw [at20_14]; simp
  have at21_14 : t21.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t21,advance_other,proceeded,redirected,stored_other,store_other]
    exact at20_14
  have ex21 := Observed.RISCV64.execute_addi (prepared c.base 21 t21) _ (.Regidx 14) (.Regidx 14) (1) (d) (reg14 _ _ ((prepare_read (by decide)).trans at21_14)) (put14 _ _)
  let t22 := advanceRegister c.base 21 t21 .x14 (d+1)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x14 (d+1) rfl (by decide) rfl ex21
  have edge21 : Recorded c (event c.base 21) t21 t22 := h21.recorded rfl
  have at22_14 : t22.regs.get? .x14 = some (d+1) := advance_known _ _ _ _ _ (by decide)
  have at22_15 : t22.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [t22,t21,t20,advance_other,proceeded,redirected,stored_other,store_other]
    exact at19_15
  have ex22 := execute_srli (prepared c.base 22 t22) _ (.Regidx 15) (.Regidx 15) (v) (reg15 _ _ ((prepare_read (by decide)).trans at22_15)) (put15 _ _)
  let t23 := advanceRegister c.base 22 t22 .x15 (v >>> 7)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x15 (v >>> 7) rfl (by decide) rfl ex22
  have edge22 : Recorded c (event c.base 22) t22 t23 := h22.recorded rfl
  have at23_15 : t23.regs.get? .x15 = some (v >>> 7) := advance_known _ _ _ _ _ (by decide)
  let t18 := redirect c.base 23 18 t23
  obtain ⟨h23,l18⟩ := l23.taken (j:=18) e (jump23 e l23)
  have edge23 : Recorded c (event c.base 23) t23 t18 := h23.recorded rfl
  have at18_10 : t18.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t18,t23,t22,t21,t20,t19,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.request
  have at18_11 : t18.regs.get? .x11 = some (a) := by
    simp (disch := decide) only [t18,t23,t22,t21,t20,t19,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.src
  have at18_12 : t18.regs.get? .x12 = some (c.dst) := by
    simp (disch := decide) only [t18,t23,t22,t21,t20,t19,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.dest
  have at18_13 : t18.regs.get? .x13 = some (c.output) := by
    simp (disch := decide) only [t18,t23,t22,t21,t20,t19,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.output
  have at18_14 : t18.regs.get? .x14 = some (d+1) := by
    simp (disch := decide) only [t18,t23,advance_other,proceeded,redirected,stored_other,store_other]
    exact at22_14
  have at18_15 : t18.regs.get? .x15 = some (v >>> 7) := by
    simp (disch := decide) only [t18,advance_other,proceeded,redirected,stored_other,store_other]
    exact at23_15
  have at18_17 : t18.regs.get? .x17 = some (128#64) := by
    simp (disch := decide) only [t18,t23,t22,t21,t20,t19,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.limit
  exact ⟨t18,edge18 (edge19 (edge20 (edge21 (edge22 (edge23 (.done _)))))),⟨l18,at18_10,at18_11,at18_12,at18_13,at18_14,at18_15,at18_17,h.delta.byte (.inr dw) ((v ||| 128).truncate 8)⟩,rfl⟩


end Libp2p.PBBytes.RISCV64
