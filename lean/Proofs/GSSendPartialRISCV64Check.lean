import Proofs.GSSendPartialRISCV64Resume
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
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

theorem check (e : Boundary c p s) (z : Reserved c p s) (h : Ready c p s t 21 (allocated c p s)) :
    ∃ u, Segment c.base c.caller t (checkPhase c) u ∧
      Ready c p s u (if place c.q = 0 then 58 else 24) (allocated c p s) ∧
      u.regs.get? .x11 = some c.input ∧ u.regs.get? .x12 = some (place c.q) := by
  let m21 := t
  obtain ⟨l21,sp,mem⟩ := h
  have rd11 : loadWord p m21 (c.frame+16) = c.input := by
    rw [sameRead p mem]; exact (pointers e z).2
  have p21 : m21.regs.get? .x2 = some (c.frame) := sp
  have ok21 : c.readable (c.frame+16) 8 := ⟨rfl,(.inl (.inl (.inr (.inr (.inl rfl)))))⟩
  let m22 := advanceRegister c.base 21 m21 .x11 (c.input)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=c.frame) (a:=c.frame+16) (word:=c.input) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok21 (alignRead e ok21) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p21)) rd11 put11 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+16,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p21]; rfl

  have mem22 : m22.mem = (allocated c p s).mem := mem
  have rd12 : loadWord p m22 (c.input+8) = place c.q := by
    rw [sameRead p mem22]; exact z.placeRead
  have p22 : m22.regs.get? .x11 = some (c.input) := advance_known _ _ _ _ _ (by decide)
  have ok22 : c.readable (c.input+8) 8 := ⟨rfl,.inl (.inr (.inl (.inr (.inl rfl))))⟩
  let m23 := advanceRegister c.base 22 m22 .x12 (place c.q)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.input) (a:=c.input+8) (word:=place c.q) e
    (.Regidx 11) (.Regidx 12) 8 .x12 id rfl ok22 (alignRead e ok22) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p22)) rd12 put12 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.input+8,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [p22]; rfl

  have v23 : m23.regs.get? .x12 = some (place c.q) := advance_known _ _ _ _ _ (by decide)
  let m24 := go c.base 23 58 m23 (place c.q = 0#64)
  obtain ⟨h23,l24⟩ := l23.choose (j:=58) (k:=24) e rfl (place c.q = 0#64)
    (branch23 e l23 v23)
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl

  refine ⟨m24,r21 (r22 (r23 (.done _))),⟨l24,?_,(go_mem _ _ _ _ _).trans mem⟩,?_,?_⟩
  all_goals simp (disch := decide) only [m24,m23,m22,m21,go_other,advance_other,advance_known,sp]

theorem emitDelta {P : Word → Prop} (d : Delta p P s t) (a : Word) (xs : List Byte)
    (fits : ∀ i < xs.length, P (a+word i)) : Delta p P s (emit (writeByte p) a t xs) := by
  induction xs generalizing t a with
  | nil => exact d
  | cons x xs ih =>
    apply ih (d.byte (by simpa [word,GSRpc.word,GSAlloc.word] using fits 0 (by simp)) x)
    intro i hi
    simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using fits (1 + i) (by simp; omega)



end Libp2p.GSSendPartial.RISCV64
