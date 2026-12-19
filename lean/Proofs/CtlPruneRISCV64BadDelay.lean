import Models.CtlPruneRISCV64Cases
import Proofs.CtlPruneRISCV64Advance
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {pos : Nat} {f : Fields}

theorem badDelayPath (e : Boundary c p s) (h : Advanced c p s t pos f)
    (cond1 : ¬ ((answer c pos).key >>> 3 = 1#64))
    (cond3 : (answer c pos).key >>> 3 = 3#64)
    (cond4 : ¬ ((answer c pos).key &&& 7#64 = 0#64)) :
    ∃ u, Segment c.base c.caller t (badDelayEvents c) u ∧
      Cursor c p s u (pos+(answer c pos).next.toNat) f := by
  let m36 := t
  have l36 : Live c p s m36 36 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex36 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 36 m36) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m37 := advanceRegister c.base 36 m36 .x5 (1#64)
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x5 (1#64) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have p37_15 : m37.regs.get? .x15 = some ((answer c pos).key >>> 3) := by
    simp (disch := decide) only [m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have p37_5 : m37.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have run37 := (stepBranch (j:=45) (k:=38) e l37 32
    (.Regidx 15) (.Regidx 5) .BNE ((answer c pos).key >>> 3) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p37_15)) (reg5 _ _ ((prepare_read (by decide)).trans p37_5))).1
  have test37 : BehaviourPenalty.RISCV64.branchTaken .BNE ((answer c pos).key >>> 3) (1#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,cond1]
  rw [test37] at run37
  let m45 := redirect c.base 37 45 m37
  obtain ⟨h37,l45⟩ := l37.taken (j:=45) e run37
  have r37 : Recorded c (event c.base 37) m37 m45 := h37.recorded rfl
  have ex45 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 45 m45) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
    rfl (put5 _ _)
  let m46 := advanceRegister c.base 45 m45 .x5 (3#64)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x5 (3#64) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have p46_15 : m46.regs.get? .x15 = some ((answer c pos).key >>> 3) := by
    simp (disch := decide) only [m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have p46_5 : m46.regs.get? .x5 = some (3#64) := by
    simp (disch := decide) only [m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have run46 := (stepBranch (j:=15) (k:=47) e l46 8068
    (.Regidx 15) (.Regidx 5) .BNE ((answer c pos).key >>> 3) (3#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p46_15)) (reg5 _ _ ((prepare_read (by decide)).trans p46_5))).1
  have test46 : BehaviourPenalty.RISCV64.branchTaken .BNE ((answer c pos).key >>> 3) (3#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,cond3]
  rw [test46] at run46
  let m47 := proceed c.base 46 m46
  obtain ⟨h46,l47⟩ := l46.fall (j:=47) e rfl run46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have p47_16 : m47.regs.get? .x16 = some ((answer c pos).key &&& 7#64) := by
    simp (disch := decide) only [m47,m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have run47 := (stepBranch (j:=15) (k:=48) e l47 8064
    (.Regidx 16) (.Regidx 0) .BNE ((answer c pos).key &&& 7#64) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p47_16)) rfl).1
  have test47 : BehaviourPenalty.RISCV64.branchTaken .BNE ((answer c pos).key &&& 7#64) (0#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,cond4]
  rw [test47] at run47
  let m15 := redirect c.base 47 15 m47
  obtain ⟨h47,l15⟩ := l47.taken (j:=15) e run47
  have r47 : Recorded c (event c.base 47) m47 m15 := h47.recorded rfl
  refine ⟨m15,?_,⟨⟨⟨l15.stable,h.frame,h.saved⟩,l15.pc,?_⟩,h.fresh⟩⟩
  · exact (r36 (r37 (r45 (r46 (r47 (.done _))))))
  · simp (disch := decide) only [m15,m47,m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack]

end Libp2p.CtlPrune.RISCV64
