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
theorem runstartTrace (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (startTrace c) u ∧
      Held c p s u 9 c.src c.dst c.q.key ∧ u.mem = s.mem := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨field,_,src,dst⟩ := e.fields
  let t1 := advanceRegister c.base 0 t0 .x14 (word c.q.src)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.state) (a:=c.state+16) (word:=word c.q.src) e
    (.Regidx 10) (.Regidx 14) 16 .x14 id rfl (.inl ⟨rfl,.inr (.inr (.inl rfl))⟩) (aligned_offset _ 16 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans e.statePtr)) src put14 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.state+16,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x10).map (fun x => (x + 16#64,8))) = _
    rw [e.statePtr]; rfl
  have at1_14 : t1.regs.get? .x14 = some (word c.q.src) := advance_known _ _ _ _ _ (by decide)
  have at1_11 : t1.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,stored_other,store_other]
    exact e.actionPtr
  have ex1 := Observed.RISCV64.execute_add (prepared c.base 1 t1) _ (.Regidx 14) (.Regidx 11) (.Regidx 11)
    (c.actions) (word c.q.src) (reg11 _ _ ((prepare_read (by decide)).trans at1_11)) (reg14 _ _ ((prepare_read (by decide)).trans at1_14)) (put11 _ _)
  let t2 := advanceRegister c.base 1 t1 .x11 (c.src)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x11 (c.src) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  have at2_11 : t2.regs.get? .x11 = some (c.src) := advance_known _ _ _ _ _ (by decide)
  have at2_10 : t2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,stored_other,store_other]
    exact e.statePtr
  let t3 := advanceRegister c.base 2 t2 .x14 (word c.q.dst)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.state) (a:=c.state+24) (word:=word c.q.dst) e
    (.Regidx 10) (.Regidx 14) 24 .x14 id rfl (.inl ⟨rfl,.inr (.inr (.inr rfl))⟩) (aligned_offset _ 24 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans at2_10)) dst put14 rfl (by decide) rfl
  have edge2 : Recorded c (event c.base 2 (some (c.state+24,8))) t2 t3 := by
    apply h2.recorded
    change event c.base 2 ((t2.regs.get? .x10).map (fun x => (x + 24#64,8))) = _
    rw [at2_10]; rfl
  have at3_14 : t3.regs.get? .x14 = some (word c.q.dst) := advance_known _ _ _ _ _ (by decide)
  have at3_12 : t3.regs.get? .x12 = some (c.input) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,stored_other,store_other]
    exact e.inputPtr
  have ex3 := Observed.RISCV64.execute_add (prepared c.base 3 t3) _ (.Regidx 14) (.Regidx 12) (.Regidx 12)
    (c.input) (word c.q.dst) (reg12 _ _ ((prepare_read (by decide)).trans at3_12)) (reg14 _ _ ((prepare_read (by decide)).trans at3_14)) (put12 _ _)
  let t4 := advanceRegister c.base 3 t3 .x12 (c.dst)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x12 (c.dst) rfl (by decide) rfl ex3
  have edge3 : Recorded c (event c.base 3) t3 t4 := h3.recorded rfl
  have at4_12 : t4.regs.get? .x12 = some (c.dst) := advance_known _ _ _ _ _ (by decide)
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 4 t4) _ (.Regidx 12) (.Regidx 14) (0) (c.dst) (reg12 _ _ ((prepare_read (by decide)).trans at4_12)) (put14 _ _)
  have mv : c.dst + sign_extend (m:=64) (0#12) = c.dst := BitVec.add_zero _
  erw [mv] at ex4
  let t5 := advanceRegister c.base 4 t4 .x14 (c.dst)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x14 (c.dst) rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  have at5_14 : t5.regs.get? .x14 = some (c.dst) := advance_known _ _ _ _ _ (by decide)
  have at5_10 : t5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t5,t4,t3,advance_other,proceeded,redirected,stored_other,store_other]
    exact at2_10
  let t6 := advanceRegister c.base 5 t5 .x15 (c.q.field.toBitVec)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.state) (a:=c.state) (word:=c.q.field.toBitVec) e
    (.Regidx 10) (.Regidx 15) 0 .x15 id rfl (.inl ⟨rfl,.inl rfl⟩) e.stateAligned (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans at5_10)) field put15 rfl (by decide) rfl
  have edge5 : Recorded c (event c.base 5 (some (c.state,8))) t5 t6 := by
    apply h5.recorded
    change event c.base 5 ((t5.regs.get? .x10).map (fun x => (x + 0#64,8))) = _
    rw [at5_10]; simp
  have at6_15 : t6.regs.get? .x15 = some (c.q.field.toBitVec) := advance_known _ _ _ _ _ (by decide)
  have ex6 := HeapFree.RISCV64.execute_slli3 (prepared c.base 6 t6) _ (.Regidx 15) (.Regidx 15) (c.q.field.toBitVec) (reg15 _ _ ((prepare_read (by decide)).trans at6_15)) (put15 _ _)
  let t7 := advanceRegister c.base 6 t6 .x15 (c.q.field.toBitVec <<< 3)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x15 (c.q.field.toBitVec <<< 3) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  have at7_15 : t7.regs.get? .x15 = some (c.q.field.toBitVec <<< 3) := advance_known _ _ _ _ _ (by decide)
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 7 t7) _ (.Regidx 15) (.Regidx 15) (2) (c.q.field.toBitVec <<< 3) (reg15 _ _ ((prepare_read (by decide)).trans at7_15)) (put15 _ _)
  let t8 := advanceRegister c.base 7 t7 .x15 (c.q.key)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x15 (c.q.key) rfl (by decide) rfl ex7
  have edge7 : Recorded c (event c.base 7) t7 t8 := h7.recorded rfl
  have at8_15 : t8.regs.get? .x15 = some (c.q.key) := advance_known _ _ _ _ _ (by decide)
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 t8) _ (.Regidx 0) (.Regidx 17) (128) 0 rfl (put17 _ _)
  let t9 := advanceRegister c.base 8 t8 .x17 (128#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x17 (128#64) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  have at9_17 : t9.regs.get? .x17 = some (128#64) := advance_known _ _ _ _ _ (by decide)
  have at9_10 : t9.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t9,t8,t7,t6,advance_other,proceeded,redirected,stored_other,store_other]
    exact at5_10
  have at9_11 : t9.regs.get? .x11 = some (c.src) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded,redirected,stored_other,store_other]
    exact at2_11
  have at9_12 : t9.regs.get? .x12 = some (c.dst) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,advance_other,proceeded,redirected,stored_other,store_other]
    exact at4_12
  have at9_13 : t9.regs.get? .x13 = some (c.output) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,stored_other,store_other]
    exact e.outputPtr
  have at9_14 : t9.regs.get? .x14 = some (c.dst) := by
    simp (disch := decide) only [t9,t8,t7,t6,advance_other,proceeded,redirected,stored_other,store_other]
    exact at5_14
  have at9_15 : t9.regs.get? .x15 = some (c.q.key) := by
    simp (disch := decide) only [t9,advance_other,proceeded,redirected,stored_other,store_other]
    exact at8_15
  exact ⟨t9,edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (.done _))))))))),⟨l9,at9_10,at9_11,at9_12,at9_13,at9_14,at9_15,at9_17,Delta.refl _ _ _⟩,rfl⟩


end Libp2p.PBBytes.RISCV64
