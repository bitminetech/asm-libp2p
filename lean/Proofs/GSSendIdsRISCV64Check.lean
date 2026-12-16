import Proofs.GSSendIdsRISCV64Resume
noncomputable section
namespace Libp2p.GSSendIds.RISCV64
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

theorem check (e : Boundary c p s) (z : Reserved c p s) (h : Ready c p s t 16 (allocated c p s)) :
    ∃ u, Segment c.base c.caller t (checkPhase c) u ∧
      Ready c p s u (if place c.q = 0 then 54 else 19) (allocated c p s) ∧
      u.regs.get? .x11 = some c.input ∧ u.regs.get? .x12 = some (place c.q) := by
  let m16 := t
  obtain ⟨l16,sp,mem⟩ := h
  have rd11 : loadWord p m16 (c.frame+16) = c.input := by
    rw [sameRead p mem]; exact (pointers e z).2
  have p16 : m16.regs.get? .x2 = some (c.frame) := sp
  have ok16 : c.readable (c.frame+16) 8 := ⟨rfl,(.inl (.inl (.inr (.inr (.inl rfl)))))⟩
  let m17 := advanceRegister c.base 16 m16 .x11 (c.input)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+16) (word:=c.input) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok16 (alignRead e ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p16)) rd11 put11 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+16,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p16]; rfl

  have mem17 : m17.mem = (allocated c p s).mem := mem
  have rd12 : loadWord p m17 (c.input+8) = place c.q := by
    rw [sameRead p mem17]; exact z.placeRead
  have p17 : m17.regs.get? .x11 = some (c.input) := advance_known _ _ _ _ _ (by decide)
  have ok17 : c.readable (c.input+8) 8 := ⟨rfl,.inl (.inr (.inl (.inr (.inl rfl))))⟩
  let m18 := advanceRegister c.base 17 m17 .x12 (place c.q)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.input) (a:=c.input+8) (word:=place c.q) e
    (.Regidx 11) (.Regidx 12) 8 .x12 id rfl ok17 (alignRead e ok17) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p17)) rd12 put12 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.input+8,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [p17]; rfl

  have v18 : m18.regs.get? .x12 = some (place c.q) := advance_known _ _ _ _ _ (by decide)
  let m19 := go c.base 18 54 m18 (place c.q = 0#64)
  obtain ⟨h18,l19⟩ := l18.choose (j:=54) (k:=19) e rfl (place c.q = 0#64)
    (branch18 e l18 v18)
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl

  refine ⟨m19,r16 (r17 (r18 (.done _))),⟨l19,?_,(go_mem _ _ _ _ _).trans mem⟩,?_,?_⟩
  all_goals simp (disch := decide) only [m19,m18,m17,m16,go_other,advance_other,advance_known,sp]

theorem emitDelta {P : Word → Prop} (d : Delta p P s t) (a : Word) (xs : List Byte)
    (fits : ∀ i < xs.length, P (a+word i)) : Delta p P s (emit (writeByte p) a t xs) := by
  induction xs generalizing t a with
  | nil => exact d
  | cons x xs ih =>
    apply ih (d.byte (by simpa [word,GSRpc.word,GSAlloc.word] using fits 0 (by simp)) x)
    intro i hi
    simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using fits (1 + i) (by simp; omega)



end Libp2p.GSSendIds.RISCV64
