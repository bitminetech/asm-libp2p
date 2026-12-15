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



theorem empty (e : Boundary c p s) {i : Nat} (d : Cursor c p s t i 6)
    (hi : i = c.q.entries.length) :
    ∃ u, Segment c.base c.caller t [event c.base 6,event c.base 34] u ∧ Output c p s u sentinel ∧ u.mem = s.mem := by
  have test6 := congrArg word hi
  let t0 := t
  have l0 := d.live
  have ex6 := branch6 e l0 d.idx d.len
  dsimp only at ex6
  erw [if_pos test6] at ex6
  let t1 := redirect c.base 6 34 t0
  obtain ⟨h6,l1⟩ := l0.taken (j:=34) e ex6
  have edge6 : Recorded c (event c.base 6) t0 t1 := h6.recorded rfl
  let m34 := prepared c.base 34 t1
  have ex34 := Observed.RISCV64.execute_addi m34 _ (.Regidx 0) (.Regidx 17) (-1) 0 rfl (put17 m34 _)
  let t2 := advanceRegister c.base 34 t1 .x17 (sentinel)
  obtain ⟨h34,l2⟩ := l1.writeReg (j:=35) e .x17 (sentinel) rfl (by decide) rfl ex34
  have edge34 : Recorded c (event c.base 34) t1 t2 := h34.recorded rfl
  have r12at2 : t2.regs.get? .x12 = some (c.out) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r17at2 : t2.regs.get? .x17 = some (sentinel) := by
    exact (advance_known _ _ _ _ _ (by decide))
  exact ⟨t2,edge6 (edge34 (.done _)),⟨l2,r12at2,r17at2⟩,d.mem⟩

end Libp2p.OnTopicParams.RISCV64
