import Proofs.OnTopicParamsRISCV64Ready
noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem mark (e : Boundary c p s) {i : Nat} (hi : i < c.q.entries.length)
    (d : Cursor c p s t i 12) :
    ∃ u, Segment c.base c.caller t (markTrace c (c.row i)) u ∧
      Copy c p s u i 0 20 ∧ u.mem = (header (storeWord p) (c.row i) s).mem := by
  have back : c.key+8+(-8#64) = c.key := by bv_omega
  let t0 := t
  have l0 := d.live
  let m12 := prepared c.base 12 t0
  have ex12 := Observed.RISCV64.execute_addi m12 _ (.Regidx 0) (.Regidx 5) (1) 0 rfl (put5 m12 _)
  let t1 := advanceRegister c.base 12 t0 .x5 (1#64)
  obtain ⟨h12,l1⟩ := l0.writeReg (j:=13) e .x5 (1#64) rfl (by decide) rfl ex12
  have edge12 : Recorded c (event c.base 12) t0 t1 := h12.recorded rfl
  have r13at1 : t1.regs.get? .x13 = some (c.row i) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact d.ptr
  have r5at1 : t1.regs.get? .x5 = some (1#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ok13 : c.writable (c.row i) := .inr ⟨i,hi,.inl rfl⟩
  let t2 := storeAdvanced p c.base 13 t1 (c.row i) (1#64)
  obtain ⟨h13,l2⟩ := l1.store (j:=14) (ptr:=c.row i) (a:=c.row i) (word:=1#64) e
    (.Regidx 5) (.Regidx 13) 0 rfl ok13 (e.alignedWrite _ ok13) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans r13at1)) (reg5 _ _ ((prepare_read (by decide)).trans r5at1)) rfl
  have frozen13 : SameOn p t1 t2 c.arg :=
    patchAway e ok13 (1#64) _ (fun _ hx => .inr (.inl hx))
  have edge13 : Recorded c (event c.base 13 (some (c.row i,8))) t1 t2 := by
    apply h13.recorded
    change event c.base 13 ((t1.regs.get? .x13).map (fun x => (x + (0#64),8))) = _
    rw [r13at1];simp only [Option.map_some,BitVec.add_zero]
  let m14 := prepared c.base 14 t2
  have ex14 := Observed.RISCV64.execute_addi m14 _ (.Regidx 0) (.Regidx 5) (2) 0 rfl (put5 m14 _)
  let t3 := advanceRegister c.base 14 t2 .x5 (2#64)
  obtain ⟨h14,l3⟩ := l2.writeReg (j:=15) e .x5 (2#64) rfl (by decide) rfl ex14
  have edge14 : Recorded c (event c.base 14) t2 t3 := h14.recorded rfl
  have r13at3 : t3.regs.get? .x13 = some (c.row i) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact r13at1
  have r5at3 : t3.regs.get? .x5 = some (2#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ok15 : c.writable (c.row i+8) := .inr ⟨i,hi,.inr (.inl rfl)⟩
  let t4 := storeAdvanced p c.base 15 t3 (c.row i+8) (2#64)
  obtain ⟨h15,l4⟩ := l3.store (j:=16) (ptr:=c.row i) (a:=c.row i+8) (word:=2#64) e
    (.Regidx 5) (.Regidx 13) 8 rfl ok15 (e.alignedWrite _ ok15) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans r13at3)) (reg5 _ _ ((prepare_read (by decide)).trans r5at3)) rfl
  have frozen15 : SameOn p t3 t4 c.arg :=
    patchAway e ok15 (2#64) _ (fun _ hx => .inr (.inl hx))
  have edge15 : Recorded c (event c.base 15 (some (c.row i+8,8))) t3 t4 := by
    apply h15.recorded
    change event c.base 15 ((t3.regs.get? .x13).map (fun x => (x + (8#64),8))) = _
    rw [r13at3];rfl
  let m16 := prepared c.base 16 t4
  have r13at4 : t4.regs.get? .x13 = some (c.row i) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected,store_other]
    exact r13at3
  have ex16 := Observed.RISCV64.execute_addi m16 _ (.Regidx 13) (.Regidx 13) (16) _ (reg13 m16 _ ((prepare_read (by decide)).trans r13at4)) (put13 m16 _)
  let t5 := advanceRegister c.base 16 t4 .x13 (c.row i+16)
  obtain ⟨h16,l5⟩ := l4.writeReg (j:=17) e .x13 (c.row i+16) rfl (by decide) rfl ex16
  have edge16 : Recorded c (event c.base 16) t4 t5 := h16.recorded rfl
  let m17 := prepared c.base 17 t5
  have r16at5 : t5.regs.get? .x16 = some (c.key+8) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.src
  have ex17 := Observed.RISCV64.execute_addi m17 _ (.Regidx 16) (.Regidx 16) (-8) _ (reg16 m17 _ ((prepare_read (by decide)).trans r16at5)) (put16 m17 _)
  erw [back] at ex17
  let t6 := advanceRegister c.base 17 t5 .x16 (c.key)
  obtain ⟨h17,l6⟩ := l5.writeReg (j:=18) e .x16 (c.key) rfl (by decide) rfl ex17
  have edge17 : Recorded c (event c.base 17) t5 t6 := h17.recorded rfl
  let m18 := prepared c.base 18 t6
  have ex18 := Observed.RISCV64.execute_addi m18 _ (.Regidx 0) (.Regidx 5) (0) 0 rfl (put5 m18 _)
  let t7 := advanceRegister c.base 18 t6 .x5 (displacement 0)
  obtain ⟨h18,l7⟩ := l6.writeReg (j:=19) e .x5 (displacement 0) rfl (by decide) rfl ex18
  have edge18 : Recorded c (event c.base 18) t6 t7 := h18.recorded rfl
  let m19 := prepared c.base 19 t7
  have ex19 := Observed.RISCV64.execute_addi m19 _ (.Regidx 0) (.Regidx 6) (440) 0 rfl (put6 m19 _)
  let t8 := advanceRegister c.base 19 t7 .x6 (440#64)
  obtain ⟨h19,l8⟩ := l7.writeReg (j:=20) e .x6 (440#64) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t7 t8 := h19.recorded rfl
  have r13at8 : t8.regs.get? .x13 = some (c.row i+16) := by
    simp (disch := decide) only [t8,t7,t6,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r16at8 : t8.regs.get? .x16 = some (c.key) := by
    simp (disch := decide) only [t8,t7,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r12at8 : t8.regs.get? .x12 = some (c.out) := by
    simp (disch := decide) only [t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r17at8 : t8.regs.get? .x17 = some (word i) := by
    simp (disch := decide) only [t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.idx
  have r5at8 : t8.regs.get? .x5 = some (displacement 0) := by
    simp (disch := decide) only [t8,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r6at8 : t8.regs.get? .x6 = some (440#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t8,?_,⟨l8,r13at8,r16at8,r12at8,r17at8,r5at8,r6at8,?_⟩,?_⟩
  · exact edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (.done _))))))))
  · intro x hx
    refine (frozen15 x hx).trans ((frozen13 x hx).trans ?_)
    change (t.mem[(p.physical x).toNat]?).getD 0 = (s.mem[(p.physical x).toNat]?).getD 0
    rw [d.mem]
  · exact storeEq (storeEq d.mem (c.row i) 1 p) (c.row i+8) 2 p

end Libp2p.OnTopicParams.RISCV64
