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

def setUpTrace (c : Call) : List Observation :=
  [event c.base 35 (some (c.frame+24,8)), event c.base 36, event c.base 37, event c.base 38, event c.base 39]

theorem setUp (e : Boundary c p s)
    (h : At c p s t 35 (saved c p s) (controls s))
    (a10 : t.regs.get? .x10 = some (c.cell))
    (a13 : t.regs.get? .x13 = some (c.q.threshold))
    (a14 : t.regs.get? .x14 = some (c.q.deliveries)) :
    ∃ u, Segment c.base c.caller t (setUpTrace c) u ∧
      At c p s u 40 (storeWord p (saved c p s) (c.frame+24) (c.cell)) (controls s) ∧
      u.regs.get? .x10 = some (c.cell) ∧
      u.regs.get? .x13 = some (c.q.threshold) ∧
      u.regs.get? .x14 = some ((c.q.deliveries ^^^ (1#64 <<< (63 : Nat)))) ∧
      u.regs.get? .x31 = some (0#64) := by
  obtain ⟨l35,sp,mem,ctl⟩ := h
  let m35 := t
  have p35_2 : m35.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m35,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have p35_10 : m35.regs.get? .x10 = some (c.cell) := by
    simp (disch := decide) only [m35,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have ok35 : c.writable (c.frame+24) := .inl (.inr (.inr (.inr (.inl rfl))))
  let m36 := storeAdvanced p c.base 35 m35 (c.frame+24) (c.cell)
  obtain ⟨h35,l36⟩ := l35.store (j:=36) (ptr:=c.frame) (a:=c.frame+24) (word:=c.cell) e
    (.Regidx 10) (.Regidx 2) 24 rfl ok35 (alignWrite e ok35) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p35_2)) (reg10 _ _ ((prepare_read (by decide)).trans p35_10)) rfl
  have r35 : Recorded c (event c.base 35 (some (c.frame+24,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p35_2]; rfl
  have ex36 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 36 m36) _ (.Regidx 0) (.Regidx 5) .ADDI 0#64 1
    rfl (put5 _ _)
  let m37 := advanceRegister c.base 36 m36 .x5 1#64
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x5 1#64 rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have p37_5 : m37.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m37,m36,m35,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have ex37 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 37 m37) _ (.Regidx 5) (.Regidx 5) .SLLI 1#64 63
    (reg5 _ _ ((prepare_read (by decide)).trans p37_5)) (put5 _ _)
  let m38 := advanceRegister c.base 37 m37 .x5 (1#64 <<< (63 : Nat))
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x5 (1#64 <<< (63 : Nat)) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have p38_14 : m38.regs.get? .x14 = some (c.q.deliveries) := by
    simp (disch := decide) only [m38,m37,m36,m35,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have p38_5 : m38.regs.get? .x5 = some ((1#64 <<< (63 : Nat))) := by
    simp (disch := decide) only [m38,m37,m36,m35,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have ex38 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 38 m38) _ (.Regidx 14) (.Regidx 5) (.Regidx 14) .XOR c.q.deliveries (1#64 <<< (63 : Nat))
    (reg14 _ _ ((prepare_read (by decide)).trans p38_14)) (reg5 _ _ ((prepare_read (by decide)).trans p38_5)) (put14 _ _)
  let m39 := advanceRegister c.base 38 m38 .x14 (c.q.deliveries ^^^ (1#64 <<< (63 : Nat)))
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x14 (c.q.deliveries ^^^ (1#64 <<< (63 : Nat))) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have ex39 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 39 m39) _ (.Regidx 0) (.Regidx 31) .ADDI 0#64 0
    rfl (put31 _ _)
  let m40 := advanceRegister c.base 39 m39 .x31 0#64
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x31 0#64 rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  refine ⟨m40,r35 (r36 (r37 (r38 (r39 (.done _))))),⟨l40,?_,(storeEq mem (c.frame+24) (c.cell) p),?_⟩,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m40,m39,m38,m37,m36,m35,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
