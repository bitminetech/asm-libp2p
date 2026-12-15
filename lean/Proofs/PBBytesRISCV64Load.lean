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
theorem runload0 (e : Boundary c p s) {a d v : Word}
    (h : Held c p s t 17 a d v) :
    ∃ u, Segment c.base c.caller t (load0 c) u ∧
      Held c p s u 18 a d c.q.value ∧ u.mem = t.mem := by
  let t17 := t
  have l17 := h.live
  have len := sizeValue e h.delta
  let t18 := advanceRegister c.base 17 t17 .x15 (c.q.value)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.state) (a:=c.state+8) (word:=c.q.value) e
    (.Regidx 10) (.Regidx 15) 8 .x15 id rfl (.inl ⟨rfl,.inr (.inl rfl)⟩) (aligned_offset _ 8 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans h.request)) len put15 rfl (by decide) rfl
  have edge17 : Recorded c (event c.base 17 (some (c.state+8,8))) t17 t18 := by
    apply h17.recorded
    change event c.base 17 ((t17.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [h.request]; rfl
  have at18_15 : t18.regs.get? .x15 = some (c.q.value) := advance_known _ _ _ _ _ (by decide)
  have at18_10 : t18.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t18,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.request
  have at18_11 : t18.regs.get? .x11 = some (a) := by
    simp (disch := decide) only [t18,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.src
  have at18_12 : t18.regs.get? .x12 = some (c.dst) := by
    simp (disch := decide) only [t18,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.dest
  have at18_13 : t18.regs.get? .x13 = some (c.output) := by
    simp (disch := decide) only [t18,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.output
  have at18_14 : t18.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t18,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.cur
  have at18_17 : t18.regs.get? .x17 = some (128#64) := by
    simp (disch := decide) only [t18,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.limit
  exact ⟨t18,edge17 (.done _),⟨l18,at18_10,at18_11,at18_12,at18_13,at18_14,at18_15,at18_17,h.delta⟩,rfl⟩

theorem runload1 (e : Boundary c p s) {a d v : Word}
    (h : Held c p s t 26 a d v) :
    ∃ u, Segment c.base c.caller t (load1 c) u ∧
      Held c p s u 27 a d c.q.value ∧ u.mem = t.mem := by
  let t26 := t
  have l26 := h.live
  have len := sizeValue e h.delta
  let t27 := advanceRegister c.base 26 t26 .x15 (c.q.value)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.state) (a:=c.state+8) (word:=c.q.value) e
    (.Regidx 10) (.Regidx 15) 8 .x15 id rfl (.inl ⟨rfl,.inr (.inl rfl)⟩) (aligned_offset _ 8 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans h.request)) len put15 rfl (by decide) rfl
  have edge26 : Recorded c (event c.base 26 (some (c.state+8,8))) t26 t27 := by
    apply h26.recorded
    change event c.base 26 ((t26.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [h.request]; rfl
  have at27_15 : t27.regs.get? .x15 = some (c.q.value) := advance_known _ _ _ _ _ (by decide)
  have at27_10 : t27.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t27,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.request
  have at27_11 : t27.regs.get? .x11 = some (a) := by
    simp (disch := decide) only [t27,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.src
  have at27_12 : t27.regs.get? .x12 = some (c.dst) := by
    simp (disch := decide) only [t27,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.dest
  have at27_13 : t27.regs.get? .x13 = some (c.output) := by
    simp (disch := decide) only [t27,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.output
  have at27_14 : t27.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t27,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.cur
  have at27_17 : t27.regs.get? .x17 = some (128#64) := by
    simp (disch := decide) only [t27,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.limit
  exact ⟨t27,edge26 (.done _),⟨l27,at27_10,at27_11,at27_12,at27_13,at27_14,at27_15,at27_17,h.delta⟩,rfl⟩


end Libp2p.PBBytes.RISCV64
