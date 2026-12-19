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

def restoreTrace (c : Call) : List Observation :=
  [event c.base 155, event c.base 156 (some (c.frame+40,8))]

theorem restore (e : Boundary c p s) {m : Machine} {f : Controls}
    (ra : loadWord p m (c.frame+40) = c.caller)
    (h : At c p s t 155 m f) :
    ∃ u, Segment c.base c.caller t (restoreTrace c) u ∧
      At c p s u 157 m f ∧
      u.regs.get? .x1 = some (c.caller) ∧
      u.regs.get? .x10 = some (0#64) := by
  obtain ⟨l155,sp,mem,ctl⟩ := h
  let m155 := t
  have ex155 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 155 m155) _ (.Regidx 0) (.Regidx 10) .ADDI 0#64 0
    rfl (put10 _ _)
  let m156 := advanceRegister c.base 155 m155 .x10 0#64
  obtain ⟨h155,l156⟩ := l155.writeReg (j:=156) e .x10 0#64 rfl (by decide) rfl ex155
  have r155 : Recorded c (event c.base 155) m155 m156 := h155.recorded rfl
  have p156_2 : m156.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m156,m155,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok156 : c.readable (c.frame+40) 8 := canRead (.inl (.inr (.inr (.inr (.inr (rfl))))))
  have value156 : loadWord p m156 (c.frame+40) = c.caller := by
    rw [sameRead p (show m156.mem = (m).mem from mem)]
    exact ra
  let m157 := advanceRegister c.base 156 m156 .x1 (c.caller)
  obtain ⟨h156,l157⟩ := l156.load (j:=157) (ptr:=c.frame) (a:=c.frame+40) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 40 .x1 id rfl ok156 (alignRead e ok156) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p156_2)) value156 write_x1 rfl (by decide) rfl
  have r156 : Recorded c (event c.base 156 (some (c.frame+40,8))) m156 m157 := by
    apply h156.recorded
    change event c.base 156 ((m156.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p156_2]; rfl
  refine ⟨m157,r155 (r156 (.done _)),⟨l157,?_,mem,?_⟩,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,sp] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
