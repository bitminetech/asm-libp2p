import Proofs.GsProposalRISCV64Path

noncomputable section
namespace Libp2p.GsProposal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset patchWord)

set_option linter.unusedSimpArgs false
variable (p : Placement) (c : Call) (s : Machine)

private theorem pc_exact (base : Address) (i : Fin 17) :
    sequential base ⟨i.val, by omega⟩ = sitePC base ⟨i.val + 1, by omega⟩ := by
  unfold sequential sitePC
  rw [address_offset]
  have known : ∀ j : Fin 17,
      (siteAt ⟨j.val, by omega⟩).offset + (siteAt ⟨j.val, by omega⟩).encoding.width =
        (siteAt ⟨j.val + 1, by omega⟩).offset := by decide +kernel
  rw [known i]

private theorem regs_after_patch (t : Machine) (a value : Address) :
    (patchWord t a value).regs = t.regs := rfl

private theorem advMem (c : Call) (i : Fin 18) (s : Machine)
    (r : Register) (v : RegisterType r) : (writeAdvanced c i s r v).mem = s.mem := rfl

private theorem patchMem (p : Placement) (c : Call) (i : Fin 18) (t : Machine)
    (a val : Address) :
    (p.view (stored p c i t a val)) = p.view (patchWord (prepared c i t) (p.physical a) val) := rfl

private theorem prepView (p : Placement) (c : Call) (i : Fin 18) (t : Machine) :
    p.view (prepared c i t) = p.view t := rfl

theorem viewOfMemory (p : Placement) {s t : Machine} (memory : t.mem = s.mem) :
    p.view t = p.view s := by simp only [Placement.view, memory]

private theorem mem1 : (state1 p c s).mem = s.mem := by
  unfold state1
  rw [advMem]

private theorem code1 (e : Entry p c s) : ImageMapped (p.view (state1 p c s)) c.base := by
  rw [viewOfMemory p (mem1 p c s)]
  exact e.loaded

private theorem mem2 : (state2 p c s).mem = s.mem := by
  unfold state2
  rw [advMem, mem1 p c s]

private theorem code2 (e : Entry p c s) : ImageMapped (p.view (state2 p c s)) c.base := by
  rw [viewOfMemory p (mem2 p c s)]
  exact e.loaded

private theorem mem3 : (state3 p c s).mem = s.mem := by
  unfold state3
  rw [advMem, mem2 p c s]

private theorem code3 (e : Entry p c s) : ImageMapped (p.view (state3 p c s)) c.base := by
  rw [viewOfMemory p (mem3 p c s)]
  exact e.loaded

private theorem mem4 : (state4 p c s).mem = s.mem := by
  unfold state4
  rw [advMem, mem3 p c s]

private theorem code4 (e : Entry p c s) : ImageMapped (p.view (state4 p c s)) c.base := by
  rw [viewOfMemory p (mem4 p c s)]
  exact e.loaded

private theorem mem5 : (state5 p c s).mem = s.mem := by
  unfold state5
  rw [advMem, mem4 p c s]

private theorem code5 (e : Entry p c s) : ImageMapped (p.view (state5 p c s)) c.base := by
  rw [viewOfMemory p (mem5 p c s)]
  exact e.loaded

private theorem mem6 : (state6 p c s).mem = s.mem := by
  unfold state6
  rw [advMem, mem5 p c s]

private theorem code6 (e : Entry p c s) : ImageMapped (p.view (state6 p c s)) c.base := by
  rw [viewOfMemory p (mem6 p c s)]
  exact e.loaded

private theorem mem7 : (state7 p c s).mem = s.mem := by
  unfold state7
  rw [advMem, mem6 p c s]

private theorem code7 (e : Entry p c s) : ImageMapped (p.view (state7 p c s)) c.base := by
  rw [viewOfMemory p (mem7 p c s)]
  exact e.loaded

private theorem mem8 : (state8 p c s).mem = s.mem := by
  unfold state8
  rw [advMem, mem7 p c s]

private theorem code8 (e : Entry p c s) : ImageMapped (p.view (state8 p c s)) c.base := by
  rw [viewOfMemory p (mem8 p c s)]
  exact e.loaded

private theorem mem9 : (state9 p c s).mem = s.mem := by
  unfold state9
  rw [advMem, mem8 p c s]

private theorem code9 (e : Entry p c s) : ImageMapped (p.view (state9 p c s)) c.base := by
  rw [viewOfMemory p (mem9 p c s)]
  exact e.loaded

private theorem mem10 : (state10 p c s).mem = s.mem := by
  unfold state10
  rw [advMem, mem9 p c s]

private theorem code10 (e : Entry p c s) : ImageMapped (p.view (state10 p c s)) c.base := by
  rw [viewOfMemory p (mem10 p c s)]
  exact e.loaded

private theorem mem11 : (state11 p c s).mem = s.mem := by
  unfold state11
  rw [advMem, mem10 p c s]

private theorem code11 (e : Entry p c s) : ImageMapped (p.view (state11 p c s)) c.base := by
  rw [viewOfMemory p (mem11 p c s)]
  exact e.loaded

private theorem mem12 : (state12 p c s).mem = s.mem := by
  unfold state12
  rw [advMem, mem11 p c s]

private theorem code12 (e : Entry p c s) : ImageMapped (p.view (state12 p c s)) c.base := by
  rw [viewOfMemory p (mem12 p c s)]
  exact e.loaded

private theorem mem13 : (state13 p c s).mem = s.mem := by
  unfold state13
  rw [advMem, mem12 p c s]

private theorem code13 (e : Entry p c s) : ImageMapped (p.view (state13 p c s)) c.base := by
  rw [viewOfMemory p (mem13 p c s)]
  exact e.loaded

private theorem mem14 : (state14 p c s).mem = s.mem := by
  unfold state14
  rw [advMem, mem13 p c s]

private theorem code14 (e : Entry p c s) : ImageMapped (p.view (state14 p c s)) c.base := by
  rw [viewOfMemory p (mem14 p c s)]
  exact e.loaded

private theorem code15 (e : Entry p c s) : ImageMapped (p.view (state15 p c s)) c.base := by
  unfold state15
  rw [patchMem]
  apply patch_code e _ (.inl rfl : dataWrites c c.output)
  rw [prepView]
  exact code14 p c s e

private theorem code16 (e : Entry p c s) : ImageMapped (p.view (state16 p c s)) c.base := by
  unfold state16
  rw [patchMem]
  apply patch_code e _ (.inr rfl : dataWrites c (c.output + 8))
  rw [prepView]
  exact code15 p c s e

private theorem code17 (e : Entry p c s) : ImageMapped (p.view (state17 p c s)) c.base := by
  have mem : (state17 p c s).mem = (state16 p c s).mem := advMem _ _ _ _ _
  rw [viewOfMemory p mem]
  exact code16 p c s e

private theorem pc1 : (state1 p c s).regs.get? .PC = some (sitePC c.base 1) := by
  unfold state1 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (0 : Fin 17))
private theorem pc2 : (state2 p c s).regs.get? .PC = some (sitePC c.base 2) := by
  unfold state2 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (1 : Fin 17))
private theorem pc3 : (state3 p c s).regs.get? .PC = some (sitePC c.base 3) := by
  unfold state3 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (2 : Fin 17))
private theorem pc4 : (state4 p c s).regs.get? .PC = some (sitePC c.base 4) := by
  unfold state4 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (3 : Fin 17))
private theorem pc5 : (state5 p c s).regs.get? .PC = some (sitePC c.base 5) := by
  unfold state5 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (4 : Fin 17))
private theorem pc6 : (state6 p c s).regs.get? .PC = some (sitePC c.base 6) := by
  unfold state6 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (5 : Fin 17))
private theorem pc7 : (state7 p c s).regs.get? .PC = some (sitePC c.base 7) := by
  unfold state7 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (6 : Fin 17))
private theorem pc8 : (state8 p c s).regs.get? .PC = some (sitePC c.base 8) := by
  unfold state8 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (7 : Fin 17))
private theorem pc9 : (state9 p c s).regs.get? .PC = some (sitePC c.base 9) := by
  unfold state9 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (8 : Fin 17))
private theorem pc10 : (state10 p c s).regs.get? .PC = some (sitePC c.base 10) := by
  unfold state10 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (9 : Fin 17))
private theorem pc11 : (state11 p c s).regs.get? .PC = some (sitePC c.base 11) := by
  unfold state11 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (10 : Fin 17))
private theorem pc12 : (state12 p c s).regs.get? .PC = some (sitePC c.base 12) := by
  unfold state12 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (11 : Fin 17))
private theorem pc13 : (state13 p c s).regs.get? .PC = some (sitePC c.base 13) := by
  unfold state13 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (12 : Fin 17))
private theorem pc14 : (state14 p c s).regs.get? .PC = some (sitePC c.base 14) := by
  unfold state14 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (13 : Fin 17))
private theorem pc15 : (state15 p c s).regs.get? .PC = some (sitePC c.base 15) := by
  unfold state15 stored
  rw [read_put]
  exact congrArg some (pc_exact c.base (14 : Fin 17))
private theorem pc16 : (state16 p c s).regs.get? .PC = some (sitePC c.base 16) := by
  unfold state16 stored
  rw [read_put]
  exact congrArg some (pc_exact c.base (15 : Fin 17))
private theorem pc17 : (state17 p c s).regs.get? .PC = some (sitePC c.base 17) := by
  unfold state17 writeAdvanced
  rw [read_put]
  exact congrArg some (pc_exact c.base (16 : Fin 17))

theorem step0 (e : Entry p c s) : ClosedSingle p c 0 s (state1 p c s) := by
  apply closed_load e ((Stable.refl p s)) e.loaded 0 e.pc
    (.Regidx 10) (.Regidx 5) .x5 (by decide) id 640 rfl
    (c.config) (c.config + 640) rfl (.inl rfl)
  · intro u same
    have known : u.regs.get? .x10 = some (c.config) := by
      rw [same]
      simp (disch := decide) only [prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other, e.configArg]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ known]
  · intro u value
    rfl

theorem step1 (e : Entry p c s) : ClosedSingle p c 1 (state1 p c s) (state2 p c s) := by
  apply closed_load e ((stable_path p c s e).1) (code1 p c s e) 1 (pc1 p c s)
    (.Regidx 10) (.Regidx 6) .x6 (by decide) id 688 rfl
    (c.config) (c.config + 688) rfl (.inr (.inl rfl))
  · intro u same
    have known : u.regs.get? .x10 = some (c.config) := by
      rw [same]
      simp (disch := decide) only [state1, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other, e.configArg]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ known]
  · intro u value
    rfl

theorem step2 (e : Entry p c s) : ClosedSingle p c 2 (state2 p c s) (state3 p c s) := by
  apply closed_load e ((stable_path p c s e).2.1) (code2 p c s e) 2 (pc2 p c s)
    (.Regidx 11) (.Regidx 7) .x7 (by decide) id 0 rfl
    (c.input) (c.input) (BitVec.add_zero _) (.inr (.inr (.inl rfl)))
  · intro u same
    have known : u.regs.get? .x11 = some (c.input) := by
      rw [same]
      rw [prepared, read_put_other _ _ _ _ (by decide : .x11 ≠ .nextPC)]
      exact (((stable_path p c s e).2.1).1.registers .x11 rfl).trans e.inputArg
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x11 _ known]
  · intro u value
    rfl

theorem step3 (e : Entry p c s) : ClosedSingle p c 3 (state3 p c s) (state4 p c s) := by
  apply closed_write e ((stable_path p c s e).2.2.1) (code3 p c s e) 3 (pc3 p c s) .x5 (count p c s) (by decide)
  intro u same
  apply scalar_3
  · rw [same]
    simp (disch := decide) only [state3, state2, state1, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]
  · rw [same]
    simp (disch := decide) only [state3, state2, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]

theorem step4 (e : Entry p c s) : ClosedSingle p c 4 (state4 p c s) (state5 p c s) := by
  apply closed_write e ((stable_path p c s e).2.2.2.1) (code4 p c s e) 4 (pc4 p c s) .x6 (comparison p c s) (by decide)
  intro u same
  apply scalar_4
  · rw [same]
    simp (disch := decide) only [state4, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]
  · rw [same]
    simp (disch := decide) only [state4, state3, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]

theorem step5 (e : Entry p c s) : ClosedSingle p c 5 (state5 p c s) (state6 p c s) := by
  apply closed_write e ((stable_path p c s e).2.2.2.2.1) (code5 p c s e) 5 (pc5 p c s) .x6 (mask p c s) (by decide)
  intro u same
  apply scalar_5
  · rw [same]
    simp (disch := decide) only [state5, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]

theorem step6 (e : Entry p c s) : ClosedSingle p c 6 (state6 p c s) (state7 p c s) := by
  apply closed_write e ((stable_path p c s e).2.2.2.2.2.1) (code6 p c s e) 6 (pc6 p c s) .x5 (difference p c s) (by decide)
  intro u same
  apply scalar_6
  · rw [same]
    simp (disch := decide) only [state6, state5, state4, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]
  · rw [same]
    simp (disch := decide) only [state6, state5, state4, state3, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]

theorem step7 (e : Entry p c s) : ClosedSingle p c 7 (state7 p c s) (state8 p c s) := by
  apply closed_write e ((stable_path p c s e).2.2.2.2.2.2.1) (code7 p c s e) 7 (pc7 p c s) .x5 (rowWord p c s) (by decide)
  intro u same
  apply scalar_7
  · rw [same]
    simp (disch := decide) only [state7, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]
  · rw [same]
    simp (disch := decide) only [state7, state6, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]

theorem step8 (e : Entry p c s) : ClosedSingle p c 8 (state8 p c s) (state9 p c s) := by
  apply closed_write e ((stable_path p c s e).2.2.2.2.2.2.2.1) (code8 p c s e) 8 (pc8 p c s) .x5 (scaled p c s) (by decide)
  intro u same
  apply scalar_8
  · rw [same]
    simp (disch := decide) only [state8, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]

theorem step9 (e : Entry p c s) : ClosedSingle p c 9 (state9 p c s) (state10 p c s) := by
  apply closed_write e ((stable_path p c s e).2.2.2.2.2.2.2.2.1) (code9 p c s e) 9 (pc9 p c s) .x6 (c.base + 30) (by decide)
  intro u same
  apply scalar_9
  · rw [same, prepared, read_put_other _ _ _ _ (by decide : .PC ≠ .nextPC)]
    exact pc9 p c s

theorem step10 (e : Entry p c s) : ClosedSingle p c 10 (state10 p c s) (state11 p c s) := by
  apply closed_write e ((stable_path p c s e).2.2.2.2.2.2.2.2.2.1) (code10 p c s e) 10 (pc10 p c s) .x6 (tableAddress c) (by decide)
  intro u same
  apply scalar_10
  · rw [same]
    simp (disch := decide) only [state10, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]

theorem step11 (e : Entry p c s) : ClosedSingle p c 11 (state11 p c s) (state12 p c s) := by
  apply closed_write e ((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.1) (code11 p c s e) 11 (pc11 p c s) .x6 (wordAddress p c s) (by decide)
  intro u same
  apply scalar_11
  · rw [same]
    simp (disch := decide) only [state11, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]
  · rw [same]
    simp (disch := decide) only [state11, state10, state9, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]

theorem step12 (e : Entry p c s) : ClosedSingle p c 12 (state12 p c s) (state13 p c s) := by
  apply closed_load e ((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.1) (code12 p c s e) 12 (pc12 p c s)
    (.Regidx 6) (.Regidx 7) .x7 (by decide) id 0 rfl
    (wordAddress p c s) (wordAddress p c s) (BitVec.add_zero _) (.inr (.inr (.inr ⟨selected p s c, .inl (selected_address p c s e)⟩)))
  · intro u same
    have known : u.regs.get? .x6 = some (wordAddress p c s) := by
      rw [same]
      simp (disch := decide) only [state12, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x6 _ known]
  · intro u value
    rfl

theorem step13 (e : Entry p c s) : ClosedSingle p c 13 (state13 p c s) (state14 p c s) := by
  apply closed_load e ((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.1) (code13 p c s e) 13 (pc13 p c s)
    (.Regidx 6) (.Regidx 28) .x28 (by decide) id 8 rfl
    (wordAddress p c s) (wordAddress p c s + 8) rfl (.inr (.inr (.inr ⟨selected p s c, .inr (congrArg (· + 8) (selected_address p c s e))⟩)))
  · intro u same
    have known : u.regs.get? .x6 = some (wordAddress p c s) := by
      rw [same]
      simp (disch := decide) only [state13, state12, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x6 _ known]
  · intro u value
    rfl

theorem step14 (e : Entry p c s) : ClosedSingle p c 14 (state14 p c s) (state15 p c s) := by
  apply closed_store e ((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.2.1) (code14 p c s e) 14 (pc14 p c s)
    (.Regidx 7) (.Regidx 12) 0 rfl (c.output) (c.output) (lo p c s) (BitVec.add_zero _) (.inl rfl)
  · intro u same
    have known : u.regs.get? .x12 = some (c.output) := by
      rw [same]
      rw [prepared, read_put_other _ _ _ _ (by decide : .x12 ≠ .nextPC)]
      exact (((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.2.1).1.registers .x12 rfl).trans e.outputArg
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x12 _ known]
  · intro u same
    have known : u.regs.get? .x7 = some (lo p c s) := by
      rw [same]
      simp (disch := decide) only [state14, state13, prepared, stored, regs_after_patch, writeAdvanced, read_put, read_put_other]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x7 _ known]

private theorem store_high_advance {p c s t} (e : Entry p c s) (stable : Stable p s t)
    (loaded : ImageMapped (p.view t) c.base) (pc : t.regs.get? .PC = some (sitePC c.base 15))
    (word : Word) (found : t.regs.get? .x28 = some word) :
    ClosedSingle p c 15 t (stored p c 15 t (c.output + 8) word) := by
  refine closed_store e stable loaded 15 pc (.Regidx 28) (.Regidx 12) 8 rfl
    c.output (c.output + 8) word rfl (.inr rfl) ?_ ?_
  · intro u same
    have known : u.regs.get? .x12 = some c.output := by
      rw [same, prepared, read_put_other _ _ _ _ (by decide : .x12 ≠ .nextPC)]
      exact (stable.1.registers .x12 rfl).trans e.outputArg
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x12 _ known]
  · intro u same
    have known : u.regs.get? .x28 = some word := by
      rw [same, prepared, read_put_other _ _ _ _ (by decide : .x28 ≠ .nextPC)]
      exact found
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x28 _ known]

private theorem store_keeps_x28 (p : Placement) (c : Call) (t : Machine) (value : Word) :
    (stored p c 14 t c.output value).regs.get? .x28 = t.regs.get? .x28 := by
  unfold stored prepared
  rw [read_put_other _ _ _ _ (by decide : .x28 ≠ .PC), regs_after_patch,
    read_put_other _ _ _ _ (by decide : .x28 ≠ .nextPC)]

private theorem load_high_word (t : Machine) (word : Word) :
    (writeAdvanced c 13 t .x28 word).regs.get? .x28 = some word := by
  unfold writeAdvanced
  rw [read_put_other _ _ _ _ (by decide : .x28 ≠ .PC)]
  exact read_put _ _ _

private theorem register15 (p : Placement) (c : Call) (s : Machine) :
    (state15 p c s).regs.get? .x28 = some (hi p c s) := by
  calc
    (state15 p c s).regs.get? .x28 = (state14 p c s).regs.get? .x28 :=
      store_keeps_x28 p c (state14 p c s) (lo p c s)
    _ = some (hi p c s) := load_high_word c (state13 p c s) (hi p c s)

theorem step15 (e : Entry p c s) : ClosedSingle p c 15 (state15 p c s) (state16 p c s) :=
  store_high_advance e ((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (code15 p c s e) (pc15 p c s) (hi p c s) (register15 p c s)

theorem step16 (e : Entry p c s) : ClosedSingle p c 16 (state16 p c s) (state17 p c s) := by
  apply closed_write e ((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (code16 p c s e) 16 (pc16 p c s) .x10 (0) (by decide)
  intro u same
  exact scalar_16 u

theorem step17 (e : Entry p c s) : ClosedSingle p c 17 (state17 p c s) (state18 p c s) := by
  apply closed_return e ((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (code17 p c s e) (pc17 p c s)
  exact (((stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1.registers .x1 rfl).trans e.link

end Libp2p.GsProposal.RISCV64
