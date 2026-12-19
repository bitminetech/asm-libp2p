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

def reloadTrace (c : Call) : List Observation :=
  [event c.base 146 (some (c.frame+24,8)), event c.base 147 (some (c.frame,8)), event c.base 148 (some (c.cell+40,8)), event c.base 149, event c.base 150]

theorem reload (e : Boundary c p s) {d : Word} {f : Controls}
    (cx : loadWord p (squared c p s d) (c.frame+24) = c.cell)
    (px : loadWord p (squared c p s d) c.frame = product d)
    (fx : loadWord p (squared c p s d) (c.cell+40) = c.q.failure)
    (h : At c p s t 146 (squared c p s d) f) :
    ∃ u, Segment c.base c.caller t (reloadTrace c) u ∧
      At c p s u 40 (squared c p s d) f ∧
      u.regs.get? .x10 = some (c.cell) ∧
      u.regs.get? .x13 = some ((product d)) ∧
      u.regs.get? .x14 = some (c.q.failure) ∧
      u.regs.get? .x31 = some (1#64) := by
  obtain ⟨l146,sp,mem,ctl⟩ := h
  let m146 := t
  have p146_2 : m146.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m146,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok146 : c.readable (c.frame+24) 8 := canRead (.inl (.inr (.inr (.inr (.inl rfl)))))
  have value146 : loadWord p m146 (c.frame+24) = c.cell := by
    rw [sameRead p (show m146.mem = ((squared c p s d)).mem from mem)]
    exact cx
  let m147 := advanceRegister c.base 146 m146 .x10 (c.cell)
  obtain ⟨h146,l147⟩ := l146.load (j:=147) (ptr:=c.frame) (a:=c.frame+24) (word:=c.cell) e
    (.Regidx 2) (.Regidx 10) 24 .x10 id rfl ok146 (alignRead e ok146) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p146_2)) value146 put10 rfl (by decide) rfl
  have r146 : Recorded c (event c.base 146 (some (c.frame+24,8))) m146 m147 := by
    apply h146.recorded
    change event c.base 146 ((m146.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p146_2]; rfl
  have p147_2 : m147.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m147,m146,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok147 : c.readable (c.frame) 8 := canRead (.inl (.inl rfl))
  have value147 : loadWord p m147 (c.frame) = (product d) := by
    rw [sameRead p (show m147.mem = ((squared c p s d)).mem from mem)]
    exact px
  let m148 := advanceRegister c.base 147 m147 .x13 ((product d))
  obtain ⟨h147,l148⟩ := l147.load (j:=148) (ptr:=c.frame) (a:=c.frame) (word:=(product d)) e
    (.Regidx 2) (.Regidx 13) 0 .x13 id rfl ok147 (alignRead e ok147) (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans p147_2)) value147 put13 rfl (by decide) rfl
  have r147 : Recorded c (event c.base 147 (some (c.frame,8))) m147 m148 := by
    apply h147.recorded
    change event c.base 147 ((m147.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [p147_2]; simp
  have p148_10 : m148.regs.get? .x10 = some (c.cell) := by
    simp (disch := decide) only [m148,m147,m146,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok148 : c.readable (c.cell+40) 8 := ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))))⟩
  have value148 : loadWord p m148 (c.cell+40) = c.q.failure := by
    rw [sameRead p (show m148.mem = ((squared c p s d)).mem from mem)]
    exact fx
  let m149 := advanceRegister c.base 148 m148 .x14 (c.q.failure)
  obtain ⟨h148,l149⟩ := l148.load (j:=149) (ptr:=c.cell) (a:=c.cell+40) (word:=c.q.failure) e
    (.Regidx 10) (.Regidx 14) 40 .x14 id rfl ok148 (alignRead e ok148) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p148_10)) value148 put14 rfl (by decide) rfl
  have r148 : Recorded c (event c.base 148 (some (c.cell+40,8))) m148 m149 := by
    apply h148.recorded
    change event c.base 148 ((m148.regs.get? .x10).map fun a => (a+40#64,8)) = _
    rw [p148_10]; rfl
  have ex149 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 149 m149) _ (.Regidx 0) (.Regidx 31) .ADDI 0#64 1
    rfl (put31 _ _)
  let m150 := advanceRegister c.base 149 m149 .x31 1#64
  obtain ⟨h149,l150⟩ := l149.writeReg (j:=150) e .x31 1#64 rfl (by decide) rfl ex149
  have r149 : Recorded c (event c.base 149) m149 m150 := h149.recorded rfl
  let m40 := redirect c.base 150 40 m150
  obtain ⟨h150,l40⟩ := stepJump (j:=40) e l150 2096712 rfl rfl
  have r150 : Recorded c (event c.base 150) m150 m40 := h150.recorded rfl
  refine ⟨m40,r146 (r147 (r148 (r149 (r150 (.done _))))),⟨l40,?_,mem,?_⟩,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m40,m150,m149,m148,m147,m146,advance_known,advance_other,store_other,redirected,proceeded,sp] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
