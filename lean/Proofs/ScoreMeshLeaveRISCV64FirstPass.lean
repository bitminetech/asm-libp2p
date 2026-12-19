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

def firstPassTrace (c : Call) : List Observation :=
  [event c.base 138]

theorem firstPass (e : Boundary c p s) {m : Machine} {d : Word} {f : Controls}
    (h : At c p s t 138 m f)
    (a31 : t.regs.get? .x31 = some (0#64))
    (a13 : t.regs.get? .x13 = some (d))
    (test138 : BehaviourPenalty.RISCV64.branchTaken .BNE 0#64 0#64 = false) :
    ∃ u, Segment c.base c.caller t (firstPassTrace c) u ∧
      At c p s u 139 m f ∧
      u.regs.get? .x13 = some (d) := by
  obtain ⟨l138,sp,mem,ctl⟩ := h
  let m138 := t
  have p138_31 : m138.regs.get? .x31 = some (0#64) := by
    simp (disch := decide) only [m138,advance_known,advance_other,store_other,redirected,proceeded,sp,a31,a13]
  have run138 := (stepBranch (j:=151) (k:=139) e l138 52 (.Regidx 31) (.Regidx 0) .BNE
    0#64 0#64 rfl rfl rfl (reg31 _ _ ((prepare_read (by decide)).trans p138_31)) rfl).1
  rw [test138,if_neg (by decide : ¬false = true)] at run138
  let m139 := proceed c.base 138 m138
  obtain ⟨h138,l139⟩ := l138.fall (j:=139) e rfl run138
  have r138 : Recorded c (event c.base 138) m138 m139 := h138.recorded rfl
  refine ⟨m139,r138 (.done _),⟨l139,?_,mem,?_⟩,?_⟩
  all_goals simp (disch := decide) only [controls,m139,m138,advance_known,advance_other,store_other,redirected,proceeded,sp,a31,a13] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
