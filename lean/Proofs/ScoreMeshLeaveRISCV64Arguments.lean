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

def argumentsTrace (c : Call) : List Observation :=
  [event c.base 139 (some (c.frame,8)), event c.base 140 (some (c.frame+8,8)), event c.base 141 (some (c.frame+16,8)), event c.base 142, event c.base 143, event c.base 144]

theorem arguments (e : Boundary c p s) {d : Word} {f : Controls}
    (h : At c p s t 139 (savedCell c p s) f)
    (a13 : t.regs.get? .x13 = some (d)) :
    ∃ u, Segment c.base c.caller t (argumentsTrace c) u ∧
      At c p s u 145 (storeWord p (storeWord p (storeWord p (savedCell c p s) (c.frame) (d)) (c.frame+8) (d)) (c.frame+16) (0#64)) f ∧
      u.regs.get? .x10 = some ((c.frame + 0#64)) ∧
      u.regs.get? .x11 = some ((c.frame + 8#64)) ∧
      u.regs.get? .x12 = some ((c.frame + 16#64)) := by
  obtain ⟨l139,sp,mem,ctl⟩ := h
  let m139 := t
  have p139_2 : m139.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m139,advance_known,advance_other,store_other,redirected,proceeded,sp,a13]
  have p139_13 : m139.regs.get? .x13 = some (d) := by
    simp (disch := decide) only [m139,advance_known,advance_other,store_other,redirected,proceeded,sp,a13]
  have ok139 : c.writable (c.frame) := .inl (.inl rfl)
  let m140 := storeAdvanced p c.base 139 m139 (c.frame) (d)
  obtain ⟨h139,l140⟩ := l139.store (j:=140) (ptr:=c.frame) (a:=c.frame) (word:=d) e
    (.Regidx 13) (.Regidx 2) 0 rfl ok139 (alignWrite e ok139) (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans p139_2)) (reg13 _ _ ((prepare_read (by decide)).trans p139_13)) rfl
  have r139 : Recorded c (event c.base 139 (some (c.frame,8))) m139 m140 := by
    apply h139.recorded
    change event c.base 139 ((m139.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [p139_2]; simp
  have p140_2 : m140.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m140,m139,advance_known,advance_other,store_other,redirected,proceeded,sp,a13]
  have p140_13 : m140.regs.get? .x13 = some (d) := by
    simp (disch := decide) only [m140,m139,advance_known,advance_other,store_other,redirected,proceeded,sp,a13]
  have ok140 : c.writable (c.frame+8) := .inl (.inr (.inl rfl))
  let m141 := storeAdvanced p c.base 140 m140 (c.frame+8) (d)
  obtain ⟨h140,l141⟩ := l140.store (j:=141) (ptr:=c.frame) (a:=c.frame+8) (word:=d) e
    (.Regidx 13) (.Regidx 2) 8 rfl ok140 (alignWrite e ok140) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p140_2)) (reg13 _ _ ((prepare_read (by decide)).trans p140_13)) rfl
  have r140 : Recorded c (event c.base 140 (some (c.frame+8,8))) m140 m141 := by
    apply h140.recorded
    change event c.base 140 ((m140.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p140_2]; rfl
  have p141_2 : m141.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m141,m140,m139,advance_known,advance_other,store_other,redirected,proceeded,sp,a13]
  have ok141 : c.writable (c.frame+16) := .inl (.inr (.inr (.inl rfl)))
  let m142 := storeAdvanced p c.base 141 m141 (c.frame+16) (0#64)
  obtain ⟨h141,l142⟩ := l141.store (j:=142) (ptr:=c.frame) (a:=c.frame+16) (word:=0#64) e
    (.Regidx 0) (.Regidx 2) 16 rfl ok141 (alignWrite e ok141) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p141_2)) rfl rfl
  have r141 : Recorded c (event c.base 141 (some (c.frame+16,8))) m141 m142 := by
    apply h141.recorded
    change event c.base 141 ((m141.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p141_2]; rfl
  have p142_2 : m142.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m142,m141,m140,m139,advance_known,advance_other,store_other,redirected,proceeded,sp,a13]
  have ex142 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 142 m142) _ (.Regidx 2) (.Regidx 10) .ADDI c.frame 0
    (read_x2 _ _ ((prepare_read (by decide)).trans p142_2)) (put10 _ _)
  let m143 := advanceRegister c.base 142 m142 .x10 (c.frame + 0#64)
  obtain ⟨h142,l143⟩ := l142.writeReg (j:=143) e .x10 (c.frame + 0#64) rfl (by decide) rfl ex142
  have r142 : Recorded c (event c.base 142) m142 m143 := h142.recorded rfl
  have p143_2 : m143.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m143,m142,m141,m140,m139,advance_known,advance_other,store_other,redirected,proceeded,sp,a13]
  have ex143 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 143 m143) _ (.Regidx 2) (.Regidx 11) .ADDI c.frame 8
    (read_x2 _ _ ((prepare_read (by decide)).trans p143_2)) (put11 _ _)
  let m144 := advanceRegister c.base 143 m143 .x11 (c.frame + 8#64)
  obtain ⟨h143,l144⟩ := l143.writeReg (j:=144) e .x11 (c.frame + 8#64) rfl (by decide) rfl ex143
  have r143 : Recorded c (event c.base 143) m143 m144 := h143.recorded rfl
  have p144_2 : m144.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m144,m143,m142,m141,m140,m139,advance_known,advance_other,store_other,redirected,proceeded,sp,a13]
  have ex144 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 144 m144) _ (.Regidx 2) (.Regidx 12) .ADDI c.frame 16
    (read_x2 _ _ ((prepare_read (by decide)).trans p144_2)) (put12 _ _)
  let m145 := advanceRegister c.base 144 m144 .x12 (c.frame + 16#64)
  obtain ⟨h144,l145⟩ := l144.writeReg (j:=145) e .x12 (c.frame + 16#64) rfl (by decide) rfl ex144
  have r144 : Recorded c (event c.base 144) m144 m145 := h144.recorded rfl
  refine ⟨m145,r139 (r140 (r141 (r142 (r143 (r144 (.done _)))))),⟨l145,?_,(storeEq (storeEq (storeEq mem (c.frame) (d) p) (c.frame+8) (d) p) (c.frame+16) (0#64) p),?_⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m145,m144,m143,m142,m141,m140,m139,advance_known,advance_other,store_other,redirected,proceeded,sp,a13] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
