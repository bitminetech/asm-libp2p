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

def cmpPlusYesTrace (c : Call) : List Observation :=
  [event c.base 19, event c.base 20, event c.base 21, event c.base 22, event c.base 23, event c.base 24, event c.base 25, event c.base 26, event c.base 27, event c.base 28, event c.base 29, event c.base 30, event c.base 31]

theorem cmpPlusYes (e : Boundary c p s)
    (h : At c p s t 19 (saved c p s) (controls s))
    (a10 : t.regs.get? .x10 = some (c.cell))
    (a13 : t.regs.get? .x13 = some (c.q.threshold))
    (a14 : t.regs.get? .x14 = some (c.q.deliveries))
    (test23 : BehaviourPenalty.RISCV64.branchTaken .BLTU (2047#64 <<< (53 : Nat)) (c.q.deliveries <<< (1 : Nat)) = false)
    (test24 : BehaviourPenalty.RISCV64.branchTaken .BLTU (2047#64 <<< (53 : Nat)) (c.q.threshold <<< (1 : Nat)) = false)
    (test26 : BehaviourPenalty.RISCV64.branchTaken .BEQ ((c.q.deliveries <<< (1 : Nat)) ||| (c.q.threshold <<< (1 : Nat))) 0#64 = false)
    (test28 : BehaviourPenalty.RISCV64.branchTaken .BLT (c.q.deliveries ^^^ c.q.threshold) 0#64 = false)
    (test29 : BehaviourPenalty.RISCV64.branchTaken .BLT c.q.deliveries 0#64 = false)
    (test30 : BehaviourPenalty.RISCV64.branchTaken .BGEU c.q.deliveries c.q.threshold = false) :
    ∃ u, Segment c.base c.caller t (cmpPlusYesTrace c) u ∧
      At c p s u 35 (saved c p s) (controls s) ∧
      u.regs.get? .x10 = some (c.cell) ∧
      u.regs.get? .x13 = some (c.q.threshold) ∧
      u.regs.get? .x14 = some (c.q.deliveries) := by
  obtain ⟨l19,sp,mem,ctl⟩ := h
  let m19 := t
  have p19_14 : m19.regs.get? .x14 = some (c.q.deliveries) := by
    simp (disch := decide) only [m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have ex19 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 19 m19) _ (.Regidx 14) (.Regidx 5) .SLLI c.q.deliveries 1
    (reg14 _ _ ((prepare_read (by decide)).trans p19_14)) (put5 _ _)
  let m20 := advanceRegister c.base 19 m19 .x5 (c.q.deliveries <<< (1 : Nat))
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x5 (c.q.deliveries <<< (1 : Nat)) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have p20_13 : m20.regs.get? .x13 = some (c.q.threshold) := by
    simp (disch := decide) only [m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have ex20 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 20 m20) _ (.Regidx 13) (.Regidx 6) .SLLI c.q.threshold 1
    (reg13 _ _ ((prepare_read (by decide)).trans p20_13)) (put6 _ _)
  let m21 := advanceRegister c.base 20 m20 .x6 (c.q.threshold <<< (1 : Nat))
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x6 (c.q.threshold <<< (1 : Nat)) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have ex21 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 21 m21) _ (.Regidx 0) (.Regidx 7) .ADDI 0#64 2047
    rfl (put7 _ _)
  let m22 := advanceRegister c.base 21 m21 .x7 2047#64
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x7 2047#64 rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have p22_7 : m22.regs.get? .x7 = some (2047#64) := by
    simp (disch := decide) only [m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have ex22 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 22 m22) _ (.Regidx 7) (.Regidx 7) .SLLI 2047#64 53
    (reg7 _ _ ((prepare_read (by decide)).trans p22_7)) (put7 _ _)
  let m23 := advanceRegister c.base 22 m22 .x7 (2047#64 <<< (53 : Nat))
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x7 (2047#64 <<< (53 : Nat)) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have p23_7 : m23.regs.get? .x7 = some ((2047#64 <<< (53 : Nat))) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have p23_5 : m23.regs.get? .x5 = some ((c.q.deliveries <<< (1 : Nat))) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have run23 := (stepBranch (j:=153) (k:=24) e l23 520 (.Regidx 7) (.Regidx 5) .BLTU
    (2047#64 <<< (53 : Nat)) (c.q.deliveries <<< (1 : Nat)) rfl rfl rfl (reg7 _ _ ((prepare_read (by decide)).trans p23_7)) (reg5 _ _ ((prepare_read (by decide)).trans p23_5))).1
  rw [test23,if_neg (by decide : ¬false = true)] at run23
  let m24 := proceed c.base 23 m23
  obtain ⟨h23,l24⟩ := l23.fall (j:=24) e rfl run23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have p24_7 : m24.regs.get? .x7 = some ((2047#64 <<< (53 : Nat))) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have p24_6 : m24.regs.get? .x6 = some ((c.q.threshold <<< (1 : Nat))) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have run24 := (stepBranch (j:=153) (k:=25) e l24 516 (.Regidx 7) (.Regidx 6) .BLTU
    (2047#64 <<< (53 : Nat)) (c.q.threshold <<< (1 : Nat)) rfl rfl rfl (reg7 _ _ ((prepare_read (by decide)).trans p24_7)) (reg6 _ _ ((prepare_read (by decide)).trans p24_6))).1
  rw [test24,if_neg (by decide : ¬false = true)] at run24
  let m25 := proceed c.base 24 m24
  obtain ⟨h24,l25⟩ := l24.fall (j:=25) e rfl run24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have p25_5 : m25.regs.get? .x5 = some ((c.q.deliveries <<< (1 : Nat))) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have p25_6 : m25.regs.get? .x6 = some ((c.q.threshold <<< (1 : Nat))) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have ex25 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 25 m25) _ (.Regidx 5) (.Regidx 6) (.Regidx 7) .OR (c.q.deliveries <<< (1 : Nat)) (c.q.threshold <<< (1 : Nat))
    (reg5 _ _ ((prepare_read (by decide)).trans p25_5)) (reg6 _ _ ((prepare_read (by decide)).trans p25_6)) (put7 _ _)
  let m26 := advanceRegister c.base 25 m25 .x7 ((c.q.deliveries <<< (1 : Nat)) ||| (c.q.threshold <<< (1 : Nat)))
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x7 ((c.q.deliveries <<< (1 : Nat)) ||| (c.q.threshold <<< (1 : Nat))) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have p26_7 : m26.regs.get? .x7 = some (((c.q.deliveries <<< (1 : Nat)) ||| (c.q.threshold <<< (1 : Nat)))) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have run26 := (stepBranch (j:=155) (k:=27) e l26 516 (.Regidx 7) (.Regidx 0) .BEQ
    ((c.q.deliveries <<< (1 : Nat)) ||| (c.q.threshold <<< (1 : Nat))) 0#64 rfl rfl rfl (reg7 _ _ ((prepare_read (by decide)).trans p26_7)) rfl).1
  rw [test26,if_neg (by decide : ¬false = true)] at run26
  let m27 := proceed c.base 26 m26
  obtain ⟨h26,l27⟩ := l26.fall (j:=27) e rfl run26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have p27_14 : m27.regs.get? .x14 = some (c.q.deliveries) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have p27_13 : m27.regs.get? .x13 = some (c.q.threshold) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have ex27 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 27 m27) _ (.Regidx 14) (.Regidx 13) (.Regidx 28) .XOR c.q.deliveries c.q.threshold
    (reg14 _ _ ((prepare_read (by decide)).trans p27_14)) (reg13 _ _ ((prepare_read (by decide)).trans p27_13)) (put28 _ _)
  let m28 := advanceRegister c.base 27 m27 .x28 (c.q.deliveries ^^^ c.q.threshold)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x28 (c.q.deliveries ^^^ c.q.threshold) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have p28_28 : m28.regs.get? .x28 = some ((c.q.deliveries ^^^ c.q.threshold)) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have run28 := (stepBranch (j:=34) (k:=29) e l28 24 (.Regidx 28) (.Regidx 0) .BLT
    (c.q.deliveries ^^^ c.q.threshold) 0#64 rfl rfl rfl (reg28 _ _ ((prepare_read (by decide)).trans p28_28)) rfl).1
  rw [test28,if_neg (by decide : ¬false = true)] at run28
  let m29 := proceed c.base 28 m28
  obtain ⟨h28,l29⟩ := l28.fall (j:=29) e rfl run28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have p29_14 : m29.regs.get? .x14 = some (c.q.deliveries) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have run29 := (stepBranch (j:=32) (k:=30) e l29 12 (.Regidx 14) (.Regidx 0) .BLT
    c.q.deliveries 0#64 rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p29_14)) rfl).1
  rw [test29,if_neg (by decide : ¬false = true)] at run29
  let m30 := proceed c.base 29 m29
  obtain ⟨h29,l30⟩ := l29.fall (j:=30) e rfl run29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have p30_14 : m30.regs.get? .x14 = some (c.q.deliveries) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have p30_13 : m30.regs.get? .x13 = some (c.q.threshold) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14]
  have run30 := (stepBranch (j:=155) (k:=31) e l30 500 (.Regidx 14) (.Regidx 13) .BGEU
    c.q.deliveries c.q.threshold rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p30_14)) (reg13 _ _ ((prepare_read (by decide)).trans p30_13))).1
  rw [test30,if_neg (by decide : ¬false = true)] at run30
  let m31 := proceed c.base 30 m30
  obtain ⟨h30,l31⟩ := l30.fall (j:=31) e rfl run30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  let m35 := redirect c.base 31 35 m31
  obtain ⟨h31,l35⟩ := stepJump (j:=35) e l31 16 rfl rfl
  have r31 : Recorded c (event c.base 31) m31 m35 := h31.recorded rfl
  refine ⟨m35,r19 (r20 (r21 (r22 (r23 (r24 (r25 (r26 (r27 (r28 (r29 (r30 (r31 (.done _))))))))))))),⟨l35,?_,mem,?_⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m35,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,sp,a10,a13,a14] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
