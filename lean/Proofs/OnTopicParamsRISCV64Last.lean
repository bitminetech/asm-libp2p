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



theorem last (e : Boundary c p s) {i j : Nat}
    (hi : i < c.q.entries.length) (hj : j < 55) (endTest : j+1 = 55)
    (d : Copy c p s t i j 20) :
    ∃ u, Segment c.base c.caller t (copyTrace c (c.row i) j) u ∧
      Copy c p s u i (j+1) 26 ∧
      u.mem = (storeWord p t (c.row i+16+displacement j) (keyWord c.q j)).mem := by
  have test25 : ¬ displacement (j+1) ≠ 440 := by
    rw [ne_eq,copy_end (by omega)]
    omega
  let t0 := t
  have l0 := d.live
  let m20 := prepared c.base 20 t0
  have ex20 := Observed.RISCV64.execute_add m20 _ (.Regidx 5) (.Regidx 16) (.Regidx 7) _ _ (reg16 m20 _ ((prepare_read (by decide)).trans d.src)) (reg5 m20 _ ((prepare_read (by decide)).trans d.off)) (put7 m20 _)
  let t1 := advanceRegister c.base 20 t0 .x7 (c.key+displacement j)
  obtain ⟨h20,l1⟩ := l0.writeReg (j:=21) e .x7 (c.key+displacement j) rfl (by decide) rfl ex20
  have edge20 : Recorded c (event c.base 20) t0 t1 := h20.recorded rfl
  have r7at1 : t1.regs.get? .x7 = some (c.key+displacement j) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ok21 : c.readable (c.key+displacement j) 8 := ⟨rfl,.inr ⟨j,hj,rfl⟩⟩
  let t2 := advanceRegister c.base 21 t1 .x7 (keyWord c.q j)
  obtain ⟨h21,l2⟩ := l1.load (j:=22) (ptr:=c.key+displacement j) (a:=c.key+displacement j) (word:=keyWord c.q j) e
    (.Regidx 7) (.Regidx 7) 0 .x7 id rfl ok21 (e.alignedRead _ ok21) (BitVec.add_zero _)
    (reg7 _ _ ((prepare_read (by decide)).trans r7at1)) (keyRead e d.frozen hj) put7 rfl (by decide) rfl
  have edge21 : Recorded c (event c.base 21 (some (c.key+displacement j,8))) t1 t2 := by
    apply h21.recorded
    change event c.base 21 ((t1.regs.get? .x7).map (fun x => (x + (0#64),8))) = _
    rw [r7at1];simp only [Option.map_some,BitVec.add_zero]
  let m22 := prepared c.base 22 t2
  have r13at2 : t2.regs.get? .x13 = some (c.row i+16) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.ptr
  have r5at2 : t2.regs.get? .x5 = some (displacement j) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.off
  have ex22 := Observed.RISCV64.execute_add m22 _ (.Regidx 5) (.Regidx 13) (.Regidx 28) _ _ (reg13 m22 _ ((prepare_read (by decide)).trans r13at2)) (reg5 m22 _ ((prepare_read (by decide)).trans r5at2)) (put28 m22 _)
  let t3 := advanceRegister c.base 22 t2 .x28 (c.row i+16+displacement j)
  obtain ⟨h22,l3⟩ := l2.writeReg (j:=23) e .x28 (c.row i+16+displacement j) rfl (by decide) rfl ex22
  have edge22 : Recorded c (event c.base 22) t2 t3 := h22.recorded rfl
  have r28at3 : t3.regs.get? .x28 = some (c.row i+16+displacement j) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r7at3 : t3.regs.get? .x7 = some (keyWord c.q j) := by
    simp (disch := decide) only [t3,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ok23 : c.writable (c.row i+16+displacement j) := .inr ⟨i,hi,.inr (.inr ⟨j,hj,rfl⟩)⟩
  let t4 := storeAdvanced p c.base 23 t3 (c.row i+16+displacement j) (keyWord c.q j)
  obtain ⟨h23,l4⟩ := l3.store (j:=24) (ptr:=c.row i+16+displacement j) (a:=c.row i+16+displacement j) (word:=keyWord c.q j) e
    (.Regidx 7) (.Regidx 28) 0 rfl ok23 (e.alignedWrite _ ok23) (BitVec.add_zero _)
    (reg28 _ _ ((prepare_read (by decide)).trans r28at3)) (reg7 _ _ ((prepare_read (by decide)).trans r7at3)) rfl
  have frozen23 : SameOn p t3 t4 c.arg :=
    patchAway e ok23 (keyWord c.q j) _ (fun _ hx => .inr (.inl hx))
  have edge23 : Recorded c (event c.base 23 (some (c.row i+16+displacement j,8))) t3 t4 := by
    apply h23.recorded
    change event c.base 23 ((t3.regs.get? .x28).map (fun x => (x + (0#64),8))) = _
    rw [r28at3];simp only [Option.map_some,BitVec.add_zero]
  let m24 := prepared c.base 24 t4
  have r5at4 : t4.regs.get? .x5 = some (displacement j) := by
    simp (disch := decide) only [t4,t3,advance_other,proceeded,redirected,store_other]
    exact r5at2
  have ex24 := Observed.RISCV64.execute_addi m24 _ (.Regidx 5) (.Regidx 5) (8) _ (reg5 m24 _ ((prepare_read (by decide)).trans r5at4)) (put5 m24 _)
  erw [displacement_next] at ex24
  let t5 := advanceRegister c.base 24 t4 .x5 (displacement (j+1))
  obtain ⟨h24,l5⟩ := l4.writeReg (j:=25) e .x5 (displacement (j+1)) rfl (by decide) rfl ex24
  have edge24 : Recorded c (event c.base 24) t4 t5 := h24.recorded rfl
  have r5at5 : t5.regs.get? .x5 = some (displacement (j+1)) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r6at5 : t5.regs.get? .x6 = some (440#64) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.len
  have ex25 := branch25 e l5 r5at5 r6at5
  dsimp only at ex25
  erw [if_neg test25] at ex25
  let t6 := proceed c.base 25 t5
  obtain ⟨h25,l6⟩ := l5.fall (j:=26) e rfl ex25
  have edge25 : Recorded c (event c.base 25) t5 t6 := h25.recorded rfl
  have r13at6 : t6.regs.get? .x13 = some (c.row i+16) := by
    simp (disch := decide) only [t6,t5,t4,t3,advance_other,proceeded,redirected,store_other]
    exact r13at2
  have r16at6 : t6.regs.get? .x16 = some (c.key) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.src
  have r12at6 : t6.regs.get? .x12 = some (c.out) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r17at6 : t6.regs.get? .x17 = some (word i) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.idx
  have r5at6 : t6.regs.get? .x5 = some (displacement (j+1)) := by
    simp (disch := decide) only [t6,advance_other,proceeded,redirected,store_other]
    exact r5at5
  have r6at6 : t6.regs.get? .x6 = some (440#64) := by
    simp (disch := decide) only [t6,advance_other,proceeded,redirected,store_other]
    exact r6at5
  refine ⟨t6,?_,⟨l6,r13at6,r16at6,r12at6,r17at6,r5at6,r6at6,?_⟩,rfl⟩
  · exact edge20 (edge21 (edge22 (edge23 (edge24 (edge25 (.done _))))))
  · intro x hx
    exact (frozen23 x hx).trans (d.frozen x hx)

end Libp2p.OnTopicParams.RISCV64
