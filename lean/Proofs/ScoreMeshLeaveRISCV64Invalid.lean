import Proofs.ScoreMeshLeaveRISCV64Stage

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 18000000

def invalidTrace (c : Call) : List Observation :=
  [event c.base 153]

theorem invalid (e : Boundary c p s) {m : Machine} {f : Controls}
    (h : At c p s t 153 m f) :
    ∃ u, Segment c.base c.caller t (invalidTrace c) u ∧
      At c p s u 154 m f ∧
      u.regs.get? .x12 = some (16#64) := by
  obtain ⟨l153,sp,mem,ctl⟩ := h
  let m153 := t
  have ex153 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 153 m153) _ (.Regidx 0) (.Regidx 12) .ADDI 0#64 16
    rfl (put12 _ _)
  let m154 := advanceRegister c.base 153 m153 .x12 16#64
  obtain ⟨h153,l154⟩ := l153.writeReg (j:=154) e .x12 16#64 rfl (by decide) rfl ex153
  have r153 : Recorded c (event c.base 153) m153 m154 := h153.recorded rfl
  refine ⟨m154,r153 (.done _),⟨l154,?_,mem,?_⟩,?_⟩
  all_goals simp (disch := decide) only [controls,m154,m153,advance_known,advance_other,store_other,redirected,proceeded,sp] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
