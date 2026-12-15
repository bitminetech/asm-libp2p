import Proofs.TopicGetScanRISCV64Call
import Proofs.TopicGetRISCV64Ready
noncomputable section
namespace Libp2p.TopicGet.RISCV64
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



theorem hit (e : Boundary c p s) (l : Live c p s t 0)
    (d : Scan.RISCV64.Found s t c.state c.key c.out c.q (search c.q))
    (test : search c.q ≠ sentinel) :
    ∃ u, Segment c.base c.caller t (startTrace c) u ∧
      Output c p s u (search c.q) ∧ u.mem = s.mem := by
  have test1 := test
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
  erw [if_pos test1] at ex1
  let t2 := redirect c.base 1 27 t1
  obtain ⟨h1,l2⟩ := l1.taken (j:=27) e ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  have r12at2 : t2.regs.get? .x12 = some (c.out) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.outAt
  have r17at2 : t2.regs.get? .x17 = some (search c.q) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r17at1
  exact ⟨t2,edge0 (edge1 (.done _)),⟨l2,r12at2,r17at2⟩,d.mem⟩

end Libp2p.TopicGet.RISCV64
