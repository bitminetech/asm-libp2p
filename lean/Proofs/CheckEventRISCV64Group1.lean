import Proofs.CheckEventRISCV64Keys

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open IdxFind.RISCV64 (reg5 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put10 put11 put12 put13 put14 put15 put16 put17)

theorem advanceBlock17 (e : Boundary c p s) : Advances c p s (.g17) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 22) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  have rsz := _regs
  let m22 := t
  have l22 : Live c p s m22 22 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 22 none, event c.base 23 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 32#64 then .bad else .g18)
  split
  · rename_i hb
    have ex22 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 22 m22) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m23 := advanceRegister c.base 22 m22 .x5 (32#64)
    obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x5 (32#64) rfl (by decide) rfl ex22
    have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
    have p23_13 : m23.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m23,m22,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p23_5 : m23.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m23,m22,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run23 := (stepBranch (j:=278) (k:=24) e l23 1020
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p23_13)) (reg5 _ _ ((prepare_read (by decide)).trans p23_5))).1
    have test23 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test23] at run23
    let m278 := redirect c.base 23 278 m23
    obtain ⟨h23,l278⟩ := l23.taken (j:=278) e run23
    have r23 : Recorded c (event c.base 23) m23 m278 := h23.recorded rfl
    refine ⟨m278, (r22 (r23 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m23,m22,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m23,m22,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex22 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 22 m22) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m23 := advanceRegister c.base 22 m22 .x5 (32#64)
    obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x5 (32#64) rfl (by decide) rfl ex22
    have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
    have p23_13 : m23.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m23,m22,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p23_5 : m23.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m23,m22,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run23 := (stepBranch (j:=278) (k:=24) e l23 1020
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p23_13)) (reg5 _ _ ((prepare_read (by decide)).trans p23_5))).1
    have test23 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test23] at run23
    let m24 := proceed c.base 23 m23
    obtain ⟨h23,l24⟩ := l23.fall (j:=24) e rfl run23
    have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
    refine ⟨m24, (r22 (r23 (.done _))), h.fixed.update l24.stable ?_ l24.loaded rfl, l24.pc, ?_⟩
    · simp (disch := decide) only [m24,m23,m22,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack]
    simp (disch := decide) only [regs18,m24,m23,m22,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock18 (e : Boundary c p s) : Advances c p s (.g18) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 24) := h.pc
  have _regs : True := h.values
  let m24 := t
  have l24 : Live c p s m24 24 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 24 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 24 280 m24
  obtain ⟨h24,l280⟩ := stepJump (j:=280) e l24 1024 rfl rfl
  have r24 : Recorded c (event c.base 24) m24 m280 := h24.recorded rfl
  refine ⟨m280, (r24 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m24,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m24,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock20 (e : Boundary c p s) : Advances c p s (.g20) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 25) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m25 := t
  have l25 : Live c p s m25 25 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 25 none, event c.base 26 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 4#64 then .g28 else .g21)
  split
  · rename_i hb
    have ex25 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 25 m25) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
      rfl (put5 _ _)
    let m26 := advanceRegister c.base 25 m25 .x5 (4#64)
    obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x5 (4#64) rfl (by decide) rfl ex25
    have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
    have p26_14 : m26.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m26,m25,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p26_5 : m26.regs.get? .x5 = some (4#64) := by
      simp (disch := decide) only [m26,m25,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run26 := (stepBranch (j:=37) (k:=27) e l26 44
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (4#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p26_14)) (reg5 _ _ ((prepare_read (by decide)).trans p26_5))).1
    have test26 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (4#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test26] at run26
    let m37 := redirect c.base 26 37 m26
    obtain ⟨h26,l37⟩ := l26.taken (j:=37) e run26
    have r26 : Recorded c (event c.base 26) m26 m37 := h26.recorded rfl
    refine ⟨m37, (r25 (r26 (.done _))), h.fixed.update l37.stable ?_ l37.loaded rfl, l37.pc, ?_⟩
    · simp (disch := decide) only [m37,m26,m25,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs28,m37,m26,m25,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex25 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 25 m25) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
      rfl (put5 _ _)
    let m26 := advanceRegister c.base 25 m25 .x5 (4#64)
    obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x5 (4#64) rfl (by decide) rfl ex25
    have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
    have p26_14 : m26.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m26,m25,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p26_5 : m26.regs.get? .x5 = some (4#64) := by
      simp (disch := decide) only [m26,m25,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run26 := (stepBranch (j:=37) (k:=27) e l26 44
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (4#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p26_14)) (reg5 _ _ ((prepare_read (by decide)).trans p26_5))).1
    have test26 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (4#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test26] at run26
    let m27 := proceed c.base 26 m26
    obtain ⟨h26,l27⟩ := l26.fall (j:=27) e rfl run26
    have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
    refine ⟨m27, (r25 (r26 (.done _))), h.fixed.update l27.stable ?_ l27.loaded rfl, l27.pc, ?_⟩
    · simp (disch := decide) only [m27,m26,m25,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs21,m27,m26,m25,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock21 (e : Boundary c p s) : Advances c p s (.g21) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 27) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m27 := t
  have l27 : Live c p s m27 27 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 27 none, event c.base 28 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 32#64 then .bad else .g22)
  split
  · rename_i hb
    have ex27 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 27 m27) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m28 := advanceRegister c.base 27 m27 .x5 (32#64)
    obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x5 (32#64) rfl (by decide) rfl ex27
    have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
    have p28_13 : m28.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m28,m27,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p28_5 : m28.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m28,m27,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run28 := (stepBranch (j:=278) (k:=29) e l28 1000
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p28_13)) (reg5 _ _ ((prepare_read (by decide)).trans p28_5))).1
    have test28 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test28] at run28
    let m278 := redirect c.base 28 278 m28
    obtain ⟨h28,l278⟩ := l28.taken (j:=278) e run28
    have r28 : Recorded c (event c.base 28) m28 m278 := h28.recorded rfl
    refine ⟨m278, (r27 (r28 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex27 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 27 m27) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m28 := advanceRegister c.base 27 m27 .x5 (32#64)
    obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x5 (32#64) rfl (by decide) rfl ex27
    have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
    have p28_13 : m28.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m28,m27,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p28_5 : m28.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m28,m27,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run28 := (stepBranch (j:=278) (k:=29) e l28 1000
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p28_13)) (reg5 _ _ ((prepare_read (by decide)).trans p28_5))).1
    have test28 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test28] at run28
    let m29 := proceed c.base 28 m28
    obtain ⟨h28,l29⟩ := l28.fall (j:=29) e rfl run28
    have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
    refine ⟨m29, (r27 (r28 (.done _))), h.fixed.update l29.stable ?_ l29.loaded rfl, l29.pc, ?_⟩
    · simp (disch := decide) only [m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs22,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock22 (e : Boundary c p s) : Advances c p s (.g22) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 29) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m29 := t
  have l29 : Live c p s m29 29 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 29 (some (c.a.input + word 24,8)), event c.base 30 none, event c.base 31 none, event c.base 32 none, event c.base 33 none] u ∧ AtGate c p s x u (if c.a.q.event 24 ≥ 65537#64 then .bad else .g24)
  split
  · rename_i hb
    have p29_10 : m29.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m29,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok29 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value29 : loadWord p m29 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns22_22  _seen _safe
    let m30 := advanceRegister c.base 29 m29 .x15 (c.a.q.event 24)
    obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok29 (e.readAligned _ _ ok29) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p29_10)) value29 put15 rfl (by decide) rfl
    have r29 : Recorded c (event c.base 29 (some (c.a.input+24,8))) m29 m30 := by
      apply h29.recorded
      change event c.base 29 ((m29.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p29_10]; rfl
    have ex30 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 30 m30) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m31 := advanceRegister c.base 30 m30 .x5 (1#64)
    obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x5 (1#64) rfl (by decide) rfl ex30
    have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
    have p31_5 : m31.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m31,advance_known,advance_other,store_other,redirected,proceeded,m30,m29,rev,rsz,h.fixed.stack]
    have ex31 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 31 m31) _ (.Regidx 5) (.Regidx 5) .SLLI (1#64) 16
      (reg5 _ _ ((prepare_read (by decide)).trans p31_5)) (put5 _ _)
    let m32 := advanceRegister c.base 31 m31 .x5 (65536#64)
    obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x5 (65536#64) rfl (by decide) rfl ex31
    have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
    have p32_5 : m32.regs.get? .x5 = some (65536#64) := by
      simp (disch := decide) only [m32,advance_known,advance_other,store_other,redirected,proceeded,m31,m30,m29,rev,rsz,h.fixed.stack]
    have ex32 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 32 m32) _ (.Regidx 5) (.Regidx 5) .ADDI (65536#64) 1
      (reg5 _ _ ((prepare_read (by decide)).trans p32_5)) (put5 _ _)
    let m33 := advanceRegister c.base 32 m32 .x5 (65537#64)
    obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x5 (65537#64) rfl (by decide) rfl ex32
    have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
    have p33_15 : m33.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p33_5 : m33.regs.get? .x5 = some (65537#64) := by
      simp (disch := decide) only [m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run33 := (stepBranch (j:=278) (k:=34) e l33 980
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (65537#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p33_15)) (reg5 _ _ ((prepare_read (by decide)).trans p33_5))).1
    have test33 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (65537#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test33] at run33
    let m278 := redirect c.base 33 278 m33
    obtain ⟨h33,l278⟩ := l33.taken (j:=278) e run33
    have r33 : Recorded c (event c.base 33) m33 m278 := h33.recorded rfl
    refine ⟨m278, (r29 (r30 (r31 (r32 (r33 (.done _)))))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p29_10 : m29.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m29,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok29 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value29 : loadWord p m29 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns22_22  _seen _safe
    let m30 := advanceRegister c.base 29 m29 .x15 (c.a.q.event 24)
    obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok29 (e.readAligned _ _ ok29) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p29_10)) value29 put15 rfl (by decide) rfl
    have r29 : Recorded c (event c.base 29 (some (c.a.input+24,8))) m29 m30 := by
      apply h29.recorded
      change event c.base 29 ((m29.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p29_10]; rfl
    have ex30 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 30 m30) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m31 := advanceRegister c.base 30 m30 .x5 (1#64)
    obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x5 (1#64) rfl (by decide) rfl ex30
    have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
    have p31_5 : m31.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m31,advance_known,advance_other,store_other,redirected,proceeded,m30,m29,rev,rsz,h.fixed.stack]
    have ex31 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 31 m31) _ (.Regidx 5) (.Regidx 5) .SLLI (1#64) 16
      (reg5 _ _ ((prepare_read (by decide)).trans p31_5)) (put5 _ _)
    let m32 := advanceRegister c.base 31 m31 .x5 (65536#64)
    obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x5 (65536#64) rfl (by decide) rfl ex31
    have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
    have p32_5 : m32.regs.get? .x5 = some (65536#64) := by
      simp (disch := decide) only [m32,advance_known,advance_other,store_other,redirected,proceeded,m31,m30,m29,rev,rsz,h.fixed.stack]
    have ex32 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 32 m32) _ (.Regidx 5) (.Regidx 5) .ADDI (65536#64) 1
      (reg5 _ _ ((prepare_read (by decide)).trans p32_5)) (put5 _ _)
    let m33 := advanceRegister c.base 32 m32 .x5 (65537#64)
    obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x5 (65537#64) rfl (by decide) rfl ex32
    have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
    have p33_15 : m33.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p33_5 : m33.regs.get? .x5 = some (65537#64) := by
      simp (disch := decide) only [m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run33 := (stepBranch (j:=278) (k:=34) e l33 980
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (65537#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p33_15)) (reg5 _ _ ((prepare_read (by decide)).trans p33_5))).1
    have test33 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (65537#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test33] at run33
    let m34 := proceed c.base 33 m33
    obtain ⟨h33,l34⟩ := l33.fall (j:=34) e rfl run33
    have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
    refine ⟨m34, (r29 (r30 (r31 (r32 (r33 (.done _)))))), h.fixed.update l34.stable ?_ l34.loaded rfl, l34.pc, ?_⟩
    · simp (disch := decide) only [m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs24,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock24 (e : Boundary c p s) : Advances c p s (.g24) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 34) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m34 := t
  have l34 : Live c p s m34 34 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 34 none, event c.base 35 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 32#64) < c.a.q.event 24 then .bad else .g26)
  split
  · rename_i hb
    have p34_13 : m34.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m34,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex34 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 34 m34) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4064
      (reg13 _ _ ((prepare_read (by decide)).trans p34_13)) (put16 _ _)
    have sub34 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4064 = a - 32#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4064#12) = -32#64 from rfl)
    rw [sub34] at ex34
    let m35 := advanceRegister c.base 34 m34 .x16 ((c.a.q.event 0 - 32#64))
    obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x16 ((c.a.q.event 0 - 32#64)) rfl (by decide) rfl ex34
    have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
    have p35_16 : m35.regs.get? .x16 = some ((c.a.q.event 0 - 32#64)) := by
      simp (disch := decide) only [m35,m34,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p35_15 : m35.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m35,m34,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run35 := (stepBranch (j:=278) (k:=36) e l35 972
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p35_16)) (reg15 _ _ ((prepare_read (by decide)).trans p35_15))).1
    have test35 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test35] at run35
    let m278 := redirect c.base 35 278 m35
    obtain ⟨h35,l278⟩ := l35.taken (j:=278) e run35
    have r35 : Recorded c (event c.base 35) m35 m278 := h35.recorded rfl
    refine ⟨m278, (r34 (r35 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p34_13 : m34.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m34,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex34 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 34 m34) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4064
      (reg13 _ _ ((prepare_read (by decide)).trans p34_13)) (put16 _ _)
    have sub34 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4064 = a - 32#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4064#12) = -32#64 from rfl)
    rw [sub34] at ex34
    let m35 := advanceRegister c.base 34 m34 .x16 ((c.a.q.event 0 - 32#64))
    obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x16 ((c.a.q.event 0 - 32#64)) rfl (by decide) rfl ex34
    have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
    have p35_16 : m35.regs.get? .x16 = some ((c.a.q.event 0 - 32#64)) := by
      simp (disch := decide) only [m35,m34,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p35_15 : m35.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m35,m34,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run35 := (stepBranch (j:=278) (k:=36) e l35 972
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p35_16)) (reg15 _ _ ((prepare_read (by decide)).trans p35_15))).1
    have test35 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test35] at run35
    let m36 := proceed c.base 35 m35
    obtain ⟨h35,l36⟩ := l35.fall (j:=36) e rfl run35
    have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
    refine ⟨m36, (r34 (r35 (.done _))), h.fixed.update l36.stable ?_ l36.loaded rfl, l36.pc, ?_⟩
    · simp (disch := decide) only [m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs26,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock26 (e : Boundary c p s) : Advances c p s (.g26) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 36) := h.pc
  have _regs : True := h.values
  let m36 := t
  have l36 : Live c p s m36 36 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 36 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 36 280 m36
  obtain ⟨h36,l280⟩ := stepJump (j:=280) e l36 976 rfl rfl
  have r36 : Recorded c (event c.base 36) m36 m280 := h36.recorded rfl
  refine ⟨m280, (r36 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m36,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m36,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock28 (e : Boundary c p s) : Advances c p s (.g28) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 37) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m37 := t
  have l37 : Live c p s m37 37 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 37 none, event c.base 38 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 5#64 then .g32 else .g29)
  split
  · rename_i hb
    have ex37 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 37 m37) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 5
      rfl (put5 _ _)
    let m38 := advanceRegister c.base 37 m37 .x5 (5#64)
    obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x5 (5#64) rfl (by decide) rfl ex37
    have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
    have p38_14 : m38.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m38,m37,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p38_5 : m38.regs.get? .x5 = some (5#64) := by
      simp (disch := decide) only [m38,m37,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run38 := (stepBranch (j:=42) (k:=39) e l38 16
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (5#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p38_14)) (reg5 _ _ ((prepare_read (by decide)).trans p38_5))).1
    have test38 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (5#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test38] at run38
    let m42 := redirect c.base 38 42 m38
    obtain ⟨h38,l42⟩ := l38.taken (j:=42) e run38
    have r38 : Recorded c (event c.base 38) m38 m42 := h38.recorded rfl
    refine ⟨m42, (r37 (r38 (.done _))), h.fixed.update l42.stable ?_ l42.loaded rfl, l42.pc, ?_⟩
    · simp (disch := decide) only [m42,m38,m37,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs32,m42,m38,m37,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex37 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 37 m37) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 5
      rfl (put5 _ _)
    let m38 := advanceRegister c.base 37 m37 .x5 (5#64)
    obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x5 (5#64) rfl (by decide) rfl ex37
    have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
    have p38_14 : m38.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m38,m37,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p38_5 : m38.regs.get? .x5 = some (5#64) := by
      simp (disch := decide) only [m38,m37,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run38 := (stepBranch (j:=42) (k:=39) e l38 16
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (5#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p38_14)) (reg5 _ _ ((prepare_read (by decide)).trans p38_5))).1
    have test38 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (5#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test38] at run38
    let m39 := proceed c.base 38 m38
    obtain ⟨h38,l39⟩ := l38.fall (j:=39) e rfl run38
    have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
    refine ⟨m39, (r37 (r38 (.done _))), h.fixed.update l39.stable ?_ l39.loaded rfl, l39.pc, ?_⟩
    · simp (disch := decide) only [m39,m38,m37,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs29,m39,m38,m37,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock29 (e : Boundary c p s) : Advances c p s (.g29) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 39) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  have rsz := _regs
  let m39 := t
  have l39 : Live c p s m39 39 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 39 none, event c.base 40 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 32#64 then .bad else .g30)
  split
  · rename_i hb
    have ex39 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 39 m39) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m40 := advanceRegister c.base 39 m39 .x5 (32#64)
    obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x5 (32#64) rfl (by decide) rfl ex39
    have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
    have p40_13 : m40.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p40_5 : m40.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run40 := (stepBranch (j:=278) (k:=41) e l40 952
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p40_13)) (reg5 _ _ ((prepare_read (by decide)).trans p40_5))).1
    have test40 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test40] at run40
    let m278 := redirect c.base 40 278 m40
    obtain ⟨h40,l278⟩ := l40.taken (j:=278) e run40
    have r40 : Recorded c (event c.base 40) m40 m278 := h40.recorded rfl
    refine ⟨m278, (r39 (r40 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex39 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 39 m39) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m40 := advanceRegister c.base 39 m39 .x5 (32#64)
    obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x5 (32#64) rfl (by decide) rfl ex39
    have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
    have p40_13 : m40.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p40_5 : m40.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run40 := (stepBranch (j:=278) (k:=41) e l40 952
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p40_13)) (reg5 _ _ ((prepare_read (by decide)).trans p40_5))).1
    have test40 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test40] at run40
    let m41 := proceed c.base 40 m40
    obtain ⟨h40,l41⟩ := l40.fall (j:=41) e rfl run40
    have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
    refine ⟨m41, (r39 (r40 (.done _))), h.fixed.update l41.stable ?_ l41.loaded rfl, l41.pc, ?_⟩
    · simp (disch := decide) only [m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack]
    simp (disch := decide) only [regs30,m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock30 (e : Boundary c p s) : Advances c p s (.g30) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 41) := h.pc
  have _regs : True := h.values
  let m41 := t
  have l41 : Live c p s m41 41 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 41 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 41 280 m41
  obtain ⟨h41,l280⟩ := stepJump (j:=280) e l41 956 rfl rfl
  have r41 : Recorded c (event c.base 41) m41 m280 := h41.recorded rfl
  refine ⟨m280, (r41 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m41,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m41,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock32 (e : Boundary c p s) : Advances c p s (.g32) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 42) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m42 := t
  have l42 : Live c p s m42 42 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 42 none, event c.base 43 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 6#64 then .g36 else .g33)
  split
  · rename_i hb
    have ex42 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 42 m42) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 6
      rfl (put5 _ _)
    let m43 := advanceRegister c.base 42 m42 .x5 (6#64)
    obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x5 (6#64) rfl (by decide) rfl ex42
    have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
    have p43_14 : m43.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m43,m42,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p43_5 : m43.regs.get? .x5 = some (6#64) := by
      simp (disch := decide) only [m43,m42,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run43 := (stepBranch (j:=47) (k:=44) e l43 16
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (6#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p43_14)) (reg5 _ _ ((prepare_read (by decide)).trans p43_5))).1
    have test43 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (6#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test43] at run43
    let m47 := redirect c.base 43 47 m43
    obtain ⟨h43,l47⟩ := l43.taken (j:=47) e run43
    have r43 : Recorded c (event c.base 43) m43 m47 := h43.recorded rfl
    refine ⟨m47, (r42 (r43 (.done _))), h.fixed.update l47.stable ?_ l47.loaded rfl, l47.pc, ?_⟩
    · simp (disch := decide) only [m47,m43,m42,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs36,m47,m43,m42,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex42 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 42 m42) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 6
      rfl (put5 _ _)
    let m43 := advanceRegister c.base 42 m42 .x5 (6#64)
    obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x5 (6#64) rfl (by decide) rfl ex42
    have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
    have p43_14 : m43.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m43,m42,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p43_5 : m43.regs.get? .x5 = some (6#64) := by
      simp (disch := decide) only [m43,m42,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run43 := (stepBranch (j:=47) (k:=44) e l43 16
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (6#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p43_14)) (reg5 _ _ ((prepare_read (by decide)).trans p43_5))).1
    have test43 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (6#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test43] at run43
    let m44 := proceed c.base 43 m43
    obtain ⟨h43,l44⟩ := l43.fall (j:=44) e rfl run43
    have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
    refine ⟨m44, (r42 (r43 (.done _))), h.fixed.update l44.stable ?_ l44.loaded rfl, l44.pc, ?_⟩
    · simp (disch := decide) only [m44,m43,m42,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs33,m44,m43,m42,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
