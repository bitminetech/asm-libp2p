import Proofs.FanoutMaintainRISCV64Clear
import Proofs.FanoutMaintainChange
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
def clearEventsTo (c : Call) (n : Nat) := (List.range n).flatMap (clearEvents c)

theorem clearWalk (e : Boundary c p s) (h : ClearAt c p s t 0) (n : Nat) (hn : n ≤ c.a.q.count) :
    ∃ u, Segment c.base c.caller t (clearEventsTo c n) u ∧ ClearAt c p s u n := by
  induction n with
  | zero => exact ⟨t,.done _,h⟩
  | succ n ih =>
    obtain ⟨u,ran,arrive⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨v,step,next⟩ := clearOne e arrive hn
    refine ⟨v,?_,next⟩
    simpa [clearEventsTo,List.range_succ] using ran.append step

theorem rewind (e : Boundary c p s) (h : ClearAt c p s t c.a.q.count) :
    ∃ u, Segment c.base c.caller t (clearedEvents c ++ rewindEvents c) u ∧ KeepAt c p s u 0 := by
  have data := h.data
  rw [cleared_complete] at data
  have l38 : Live c p s t 38 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have idx := h.index
  rw [Nat.sub_self] at idx
  have run := (stepBranch (j:=45) (k:=39) e l38 28 (.Regidx 5) (.Regidx 0)
    .BEQ 0#64 0#64 rfl rfl rfl
    (reg5 _ _ ((prepare_read (by decide)).trans idx)) rfl).1
  rw [if_pos (by decide)] at run
  obtain ⟨edge,l45⟩ := l38.taken (j:=45) e run
  let m45 := redirect c.base 38 45 t
  have ex45 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 45 m45) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 0
    rfl (put5 _ _)
  have same45 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same45] at ex45
  let m46 := advanceRegister c.base 45 m45 .x5 (0)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x5 (0) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  refine ⟨m46,edge.recorded (data:=none) rfl (r45 (.done _)),
    ⟨⟨⟨l46.stable,h.frame,h.saved⟩,l46.pc,?_⟩,?_,?_,?_,?_,?_,?_,?_,data⟩⟩
  all_goals simp (disch := decide) only [m46,m45,advance_known,advance_other,redirected,h.stack,
    h.peers,h.column,h.transfer,h.list,h.stride,h.stop,word] <;> rfl

end Libp2p.FanoutMaintain.RISCV64
