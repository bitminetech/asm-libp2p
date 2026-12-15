import Proofs.OnTopicParamsScanRISCV64Call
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



theorem restart (e : Boundary c p s) (l : Live c p s t 0)
    (d : OnTopicParamsSearch.RISCV64.Found s t c.state c.key c.out c.q.toRequest (search c.q))
    (test : search c.q = sentinel) :
    ∃ u, Segment c.base c.caller t (startTrace c ++ missTrace c) u ∧
      Cursor c p s u 0 6 := by
  obtain ⟨ptr,len,src⟩ := d.absent test
  have test1 : ¬search c.q ≠ sentinel := not_not_intro test
  let t0 := t
  have l0 := l
  let m0 := prepared c.base 0 t0
  have ex0 := Observed.RISCV64.execute_addi m0 _ (.Regidx 0) (.Regidx 5) (-1) 0 rfl (put5 m0 _)
  let t1 := advanceRegister c.base 0 t0 .x5 (sentinel)
  obtain ⟨h0,l1⟩ := l0.writeReg (j:=1) e .x5 (sentinel) rfl (by decide) rfl ex0
  have edge0 : Recorded c (event c.base 0) t0 t1 := h0.recorded rfl
  have r17at1 : t1.regs.get? .x17 = some (search c.q) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact d.result
  have r5at1 : t1.regs.get? .x5 = some (sentinel) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex1 := branch1 e l1 r17at1 r5at1
  dsimp only at ex1
  erw [if_neg test1] at ex1
  let t2 := proceed c.base 1 t1
  obtain ⟨h1,l2⟩ := l1.fall (j:=2) e rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  let m2 := prepared c.base 2 t2
  have ex2 := Observed.RISCV64.execute_addi m2 _ (.Regidx 0) (.Regidx 5) (456) 0 rfl (put5 m2 _)
  let t3 := advanceRegister c.base 2 t2 .x5 (456#64)
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=3) e .x5 (456#64) rfl (by decide) rfl ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  let m3 := prepared c.base 3 t3
  have r14at3 : t3.regs.get? .x14 = some (word c.q.entries.length) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact len
  have r5at3 : t3.regs.get? .x5 = some (456#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex3 := ShellSize.RISCV64.execute_multiply m3 (.Regidx 14) (.Regidx 5) (.Regidx 5) _ _ _ (reg14 m3 _ ((prepare_read (by decide)).trans r14at3)) (reg5 m3 _ ((prepare_read (by decide)).trans r5at3)) (put5 m3 _)
  let t4 := advanceRegister c.base 3 t3 .x5 (word c.q.entries.length * 456#64)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x5 (word c.q.entries.length * 456#64) rfl (by decide) rfl ex3
  have edge3 : Recorded c (event c.base 3) t3 t4 := h3.recorded rfl
  let m4 := prepared c.base 4 t4
  have r13at4 : t4.regs.get? .x13 = some (record c.state c.q c.q.entries.length) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact ptr
  have r5at4 : t4.regs.get? .x5 = some (word c.q.entries.length * 456#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex4 := Observed.RISCV64.execute_sub m4 _ (.Regidx 5) (.Regidx 13) (.Regidx 13) _ _ (reg13 m4 _ ((prepare_read (by decide)).trans r13at4)) (reg5 m4 _ ((prepare_read (by decide)).trans r5at4)) (put13 m4 _)
  erw [rewind] at ex4
  let t5 := advanceRegister c.base 4 t4 .x13 (c.row 0)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x13 (c.row 0) rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  let m5 := prepared c.base 5 t5
  have ex5 := Observed.RISCV64.execute_addi m5 _ (.Regidx 0) (.Regidx 17) (0) 0 rfl (put17 m5 _)
  let t6 := advanceRegister c.base 5 t5 .x17 (word 0)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x17 (word 0) rfl (by decide) rfl ex5
  have edge5 : Recorded c (event c.base 5) t5 t6 := h5.recorded rfl
  have r13at6 : t6.regs.get? .x13 = some (c.row 0) := by
    simp (disch := decide) only [t6,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r14at6 : t6.regs.get? .x14 = some (word c.q.entries.length) := by
    simp (disch := decide) only [t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact r14at3
  have r16at6 : t6.regs.get? .x16 = some (c.key+8) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact src
  have r12at6 : t6.regs.get? .x12 = some (c.out) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.outAt
  have r17at6 : t6.regs.get? .x17 = some (word 0) := by
    exact (advance_known _ _ _ _ _ (by decide))
  exact ⟨t6,edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (.done _)))))),l6,d.mem,r13at6,r14at6,r16at6,r12at6,r17at6⟩

end Libp2p.OnTopicParams.RISCV64
