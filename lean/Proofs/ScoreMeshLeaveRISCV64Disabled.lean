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

def guardDisabledTrace (c : Call) : List Observation :=
  [event c.base 2 (some (c.scoring,8)), event c.base 3]

theorem guardDisabled (e : Boundary c p s)
    (h : At c p s t 2 (saved c p s) (controls s))
    (a13 : t.regs.get? .x13 = some (c.scoring))
    (test3 : BehaviourPenalty.RISCV64.branchTaken .BEQ c.q.scoring 0#64 = true) :
    ∃ u, Segment c.base c.caller t (guardDisabledTrace c) u ∧
      At c p s u 155 (saved c p s) (controls s) := by
  obtain ⟨l2,sp,mem,ctl⟩ := h
  let m2 := t
  have p2_13 : m2.regs.get? .x13 = some (c.scoring) := by
    simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a13]
  have ok2 : c.readable (c.scoring) 8 := ⟨rfl,.inl (.inl rfl)⟩
  have value2 : loadWord p m2 (c.scoring) = c.q.scoring := by
    rw [sameRead p (show m2.mem = ((saved c p s)).mem from mem)]
    exact (afterSave e _ (.inl rfl)).trans e.inputs.scoringValue
  let m3 := advanceRegister c.base 2 m2 .x5 (c.q.scoring)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.scoring) (a:=c.scoring) (word:=c.q.scoring) e
    (.Regidx 13) (.Regidx 5) 0 .x5 id rfl ok2 (alignRead e ok2) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans p2_13)) value2 put5 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.scoring,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x13).map fun a => (a+0#64,8)) = _
    rw [p2_13]; simp
  have p3_5 : m3.regs.get? .x5 = some (c.q.scoring) := by
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a13]
  have run3 := (stepBranch (j:=155) (k:=4) e l3 608 (.Regidx 5) (.Regidx 0) .BEQ
    c.q.scoring 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans p3_5)) rfl).1
  rw [test3,if_pos rfl] at run3
  let m155 := redirect c.base 3 155 m3
  obtain ⟨h3,l155⟩ := l3.taken (j:=155) e run3
  have r3 : Recorded c (event c.base 3) m3 m155 := h3.recorded rfl
  refine ⟨m155,r2 (r3 (.done _)),⟨l155,?_,mem,?_⟩⟩
  all_goals simp (disch := decide) only [controls,m155,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,a13] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
