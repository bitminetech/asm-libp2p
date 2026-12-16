import Proofs.GSSendPruneRISCV64Resume
noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)
open GSRpc (emit)
open MsPut.RISCV64 (writeByte)

theorem check (e : Boundary c p s) (z : Reserved c p s) (h : Ready c p s t 26 (allocated c p s)) :
    ∃ u, Segment c.base c.caller t (checkPhase c) u ∧
      Ready c p s u (if place c.q = 0 then 86 else 29) (allocated c p s) ∧
      u.regs.get? .x11 = some c.input ∧ u.regs.get? .x12 = some (place c.q) := by
  let m26 := t
  obtain ⟨l26,sp,mem⟩ := h
  have rd16 : loadWord p m26 (c.frame+16) = c.input := by
    rw [sameRead p mem]; exact (pointers e z).2
  have p26 : m26.regs.get? .x2 = some (c.frame) := sp
  have ok26 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl (.inr (.inr rfl)))⟩
  let m27 := advanceRegister c.base 26 m26 .x11 (c.input)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.frame) (a:=c.frame+16) (word:=c.input) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok26 (alignRead e ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p26)) rd16 put11 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+16,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p26]; rfl

  have mem27 : m27.mem = (allocated c p s).mem := mem
  have rd17 : loadWord p m27 (c.input+8) = place c.q := by
    rw [sameRead p mem27]; exact z.placeRead
  have p27 : m27.regs.get? .x11 = some (c.input) := advance_known _ _ _ _ _ (by decide)
  have ok27 : c.readable (c.input+8) 8 := ⟨rfl,.inl (.inr (.inl (.inr (.inl rfl))))⟩
  let m28 := advanceRegister c.base 27 m27 .x12 (place c.q)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.input) (a:=c.input+8) (word:=place c.q) e
    (.Regidx 11) (.Regidx 12) 8 .x12 id rfl ok27 (alignRead e ok27) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p27)) rd17 put12 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.input+8,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [p27]; rfl

  have v28 : m28.regs.get? .x12 = some (place c.q) := advance_known _ _ _ _ _ (by decide)
  let m29 := go c.base 28 86 m28 (place c.q = 0#64)
  obtain ⟨h28,l29⟩ := l28.choose (j:=86) (k:=29) e rfl (place c.q = 0#64)
    (branch28 e l28 v28)
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl

  refine ⟨m29,r26 (r27 (r28 (.done _))),⟨l29,?_,(go_mem _ _ _ _ _).trans mem⟩,?_,?_⟩
  all_goals simp (disch := decide) only [m29,m28,m27,m26,go_other,advance_other,advance_known,sp]

theorem emitDelta {P : Word → Prop} (d : Delta p P s t) (a : Word) (xs : List Byte)
    (fits : ∀ i < xs.length, P (a+word i)) : Delta p P s (emit (writeByte p) a t xs) := by
  induction xs generalizing t a with
  | nil => exact d
  | cons x xs ih =>
    apply ih (d.byte (by simpa [word,GSRpc.word,GSAlloc.word] using fits 0 (by simp)) x)
    intro i hi
    simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using fits (1 + i) (by simp; omega)



end Libp2p.GSSendPrune.RISCV64
