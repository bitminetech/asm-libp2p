import Proofs.GSAllocRISCV64Frame
noncomputable section
namespace Libp2p.GSAlloc.RISCV64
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


variable {k j pos : Nat}

theorem runStart (e : Boundary c p s)  :
    ∃ u, Segment c.base c.caller s (record c (.start)) u ∧ Sizing c p s u 6 ∧
      u.mem = (applyEdits (storeWord p) c.state c.output s (edits c.q (.start))).mem := by
  have first : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  have mv := Observed.RISCV64.execute_addi (prepared c.base 0 s) _ (.Regidx 11) (.Regidx 12) 0 c.output
    (reg11 _ _ ((prepare_read (by decide)).trans e.outputPtr)) (put12 _ _)
  have unchanged : c.output + sign_extend (m:=64) (0#12) = c.output := BitVec.add_zero _
  erw [unchanged] at mv
  let t0 := advanceRegister c.base 0 s .x12 c.output
  obtain ⟨entry,l0⟩ := first.writeReg (j:=1) e .x12 c.output rfl (by decide) rfl mv
  have firstStep : Recorded c (event c.base 0) s t0 := entry.recorded rfl
  have output : t0.regs.get? .x12 = some c.output := advance_known _ _ _ _ _ (by decide)
  have input : t0.regs.get? .x11 = some c.output :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.outputPtr
  have state : t0.regs.get? .x10 = some c.state :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.statePtr
  have eq0 : c.output + 8#64 = c.input := rfl
  have read0 : loadWord p t0 (c.input) = word c.q.bytes := by
    exact e.fields.request
  let t1 := advanceRegister c.base 1 t0 .x11 (word c.q.bytes)
  obtain ⟨h0,l1⟩ := l0.load (j:=2) (ptr:=(c.output)) (a:=c.input) (word:=word c.q.bytes) e
    (.Regidx 11) (.Regidx 11) 8 .x11 id rfl ⟨rfl,.inl rfl⟩ e.inputAligned eq0
    (reg11 _ _ ((prepare_read (by decide)).trans input)) read0 put11 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 1 (some (c.input,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 1 ((t0.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [input,Option.map_some,eq0]
  have at1_11 : t1.regs.get? .x11 = some (word c.q.bytes) := advance_known _ _ _ _ _ (by decide)
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 2 t1) _ (.Regidx 0) (.Regidx 13) (6) (0#64) rfl (put13 _ _)
  have value1 : (0#64) + sign_extend (m:=64) (6#12) = word 6 := by decide +kernel
  erw [value1] at ex1
  let t2 := advanceRegister c.base 2 t1 .x13 (word 6)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=3) e .x13 (word 6) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 2) t1 t2 := h1.recorded rfl
  have at2_13 : t2.regs.get? .x13 = some (word 6) := advance_known _ _ _ _ _ (by decide)
  have ex2 := Observed.RISCV64.execute_addi (prepared c.base 3 t2) _ (.Regidx 0) (.Regidx 14) (64) (0#64) rfl (put14 _ _)
  have value2 : (0#64) + sign_extend (m:=64) (64#12) = word (2^6) := by decide +kernel
  erw [value2] at ex2
  let t3 := advanceRegister c.base 3 t2 .x14 (word (2^6))
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=4) e .x14 (word (2^6)) rfl (by decide) rfl ex2
  have edge2 : Recorded c (event c.base 3) t2 t3 := h2.recorded rfl
  have at3_14 : t3.regs.get? .x14 = some (word (2^6)) := advance_known _ _ _ _ _ (by decide)
  have at3_10 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact state
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 4 t3) _ (.Regidx 10) (.Regidx 15) (1640) (c.state) (reg10 _ _ ((prepare_read (by decide)).trans at3_10)) (put15 _ _)
  let t4 := advanceRegister c.base 4 t3 .x15 (c.state+word (head 6))
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=5) e .x15 (c.state+word (head 6)) rfl (by decide) rfl ex3
  have edge3 : Recorded c (event c.base 4) t3 t4 := h3.recorded rfl
  have at4_15 : t4.regs.get? .x15 = some (c.state+word (head 6)) := advance_known _ _ _ _ _ (by decide)
  have at4_10 : t4.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected,store_other]
    exact at3_10
  have eq4 : (c.state) + 1472#64 = c.state+word (1472) := by rfl
  have read4 : loadWord p t4 (c.state+word (1472)) = word c.q.capacity := by
    exact e.fields.capacity
  let t5 := advanceRegister c.base 5 t4 .x16 (word c.q.capacity)
  obtain ⟨h4,l5⟩ := l4.load (j:=6) (ptr:=(c.state)) (a:=c.state+word (1472)) (word:=word c.q.capacity) e
    (.Regidx 10) (.Regidx 16) 1472 .x16 id rfl (readSlot (sizeSlot e.valid)) (aligned_offset _ (1472) e.stateAligned (sizeSlot e.valid).1) eq4
    (reg10 _ _ ((prepare_read (by decide)).trans at4_10)) read4 put16 rfl (by decide) rfl
  have edge4 : Recorded c (event c.base 5 (some (c.state+word (1472),8))) t4 t5 := by
    apply h4.recorded
    change event c.base 5 ((t4.regs.get? .x10).map (fun x => (x + 1472#64,8))) = _
    rw [at4_10,Option.map_some,eq4]
  have at5_16 : t5.regs.get? .x16 = some (word c.q.capacity) := advance_known _ _ _ _ _ (by decide)
  have at5_10 : t5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t5,advance_other,proceeded,redirected,store_other]
    exact at4_10
  have at5_11 : t5.regs.get? .x11 = some (word c.q.bytes) := by
    simp (disch := decide) only [t5,t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact at1_11
  have at5_13 : t5.regs.get? .x13 = some (word 6) := by
    simp (disch := decide) only [t5,t4,t3,advance_other,proceeded,redirected,store_other]
    exact at2_13
  have at5_14 : t5.regs.get? .x14 = some (word (2^6)) := by
    simp (disch := decide) only [t5,t4,advance_other,proceeded,redirected,store_other]
    exact at3_14
  have at5_15 : t5.regs.get? .x15 = some (c.state+word (head 6)) := by
    simp (disch := decide) only [t5,advance_other,proceeded,redirected,store_other]
    exact at4_15
  have at5_12 : t5.regs.get? .x12 = some (c.output) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact output
  exact ⟨t5,firstStep (edge0 (edge1 (edge2 (edge3 (edge4 (.done _)))))),⟨⟨l5,at5_10,at5_11,at5_13,at5_14,at5_15,at5_16⟩,at5_12,rfl⟩,rfl⟩

end Libp2p.GSAlloc.RISCV64
