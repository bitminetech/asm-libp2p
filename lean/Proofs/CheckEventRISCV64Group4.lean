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

theorem advanceBlock76 (e : Boundary c p s) : Advances c p s (.g76) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 94) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m94 := t
  have l94 : Live c p s m94 94 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 94 none, event c.base 95 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 10#64 then .g83 else .g77)
  split
  · rename_i hb
    have ex94 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 94 m94) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 10
      rfl (put5 _ _)
    let m95 := advanceRegister c.base 94 m94 .x5 (10#64)
    obtain ⟨h94,l95⟩ := l94.writeReg (j:=95) e .x5 (10#64) rfl (by decide) rfl ex94
    have r94 : Recorded c (event c.base 94) m94 m95 := h94.recorded rfl
    have p95_14 : m95.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m95,m94,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p95_5 : m95.regs.get? .x5 = some (10#64) := by
      simp (disch := decide) only [m95,m94,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run95 := (stepBranch (j:=102) (k:=96) e l95 28
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (10#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p95_14)) (reg5 _ _ ((prepare_read (by decide)).trans p95_5))).1
    have test95 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (10#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test95] at run95
    let m102 := redirect c.base 95 102 m95
    obtain ⟨h95,l102⟩ := l95.taken (j:=102) e run95
    have r95 : Recorded c (event c.base 95) m95 m102 := h95.recorded rfl
    refine ⟨m102, (r94 (r95 (.done _))), h.fixed.update l102.stable ?_ l102.loaded rfl, l102.pc, ?_⟩
    · simp (disch := decide) only [m102,m95,m94,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs83,m102,m95,m94,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex94 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 94 m94) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 10
      rfl (put5 _ _)
    let m95 := advanceRegister c.base 94 m94 .x5 (10#64)
    obtain ⟨h94,l95⟩ := l94.writeReg (j:=95) e .x5 (10#64) rfl (by decide) rfl ex94
    have r94 : Recorded c (event c.base 94) m94 m95 := h94.recorded rfl
    have p95_14 : m95.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m95,m94,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p95_5 : m95.regs.get? .x5 = some (10#64) := by
      simp (disch := decide) only [m95,m94,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run95 := (stepBranch (j:=102) (k:=96) e l95 28
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (10#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p95_14)) (reg5 _ _ ((prepare_read (by decide)).trans p95_5))).1
    have test95 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (10#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test95] at run95
    let m96 := proceed c.base 95 m95
    obtain ⟨h95,l96⟩ := l95.fall (j:=96) e rfl run95
    have r95 : Recorded c (event c.base 95) m95 m96 := h95.recorded rfl
    refine ⟨m96, (r94 (r95 (.done _))), h.fixed.update l96.stable ?_ l96.loaded rfl, l96.pc, ?_⟩
    · simp (disch := decide) only [m96,m95,m94,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs77,m96,m95,m94,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock77 (e : Boundary c p s) : Advances c p s (.g77) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 96) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m96 := t
  have l96 : Live c p s m96 96 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 96 none, event c.base 97 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 32#64 then .bad else .g78)
  split
  · rename_i hb
    have ex96 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 96 m96) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m97 := advanceRegister c.base 96 m96 .x5 (32#64)
    obtain ⟨h96,l97⟩ := l96.writeReg (j:=97) e .x5 (32#64) rfl (by decide) rfl ex96
    have r96 : Recorded c (event c.base 96) m96 m97 := h96.recorded rfl
    have p97_13 : m97.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m97,m96,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p97_5 : m97.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m97,m96,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run97 := (stepBranch (j:=278) (k:=98) e l97 724
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p97_13)) (reg5 _ _ ((prepare_read (by decide)).trans p97_5))).1
    have test97 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test97] at run97
    let m278 := redirect c.base 97 278 m97
    obtain ⟨h97,l278⟩ := l97.taken (j:=278) e run97
    have r97 : Recorded c (event c.base 97) m97 m278 := h97.recorded rfl
    refine ⟨m278, (r96 (r97 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m97,m96,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m97,m96,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex96 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 96 m96) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m97 := advanceRegister c.base 96 m96 .x5 (32#64)
    obtain ⟨h96,l97⟩ := l96.writeReg (j:=97) e .x5 (32#64) rfl (by decide) rfl ex96
    have r96 : Recorded c (event c.base 96) m96 m97 := h96.recorded rfl
    have p97_13 : m97.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m97,m96,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p97_5 : m97.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m97,m96,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run97 := (stepBranch (j:=278) (k:=98) e l97 724
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p97_13)) (reg5 _ _ ((prepare_read (by decide)).trans p97_5))).1
    have test97 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test97] at run97
    let m98 := proceed c.base 97 m97
    obtain ⟨h97,l98⟩ := l97.fall (j:=98) e rfl run97
    have r97 : Recorded c (event c.base 97) m97 m98 := h97.recorded rfl
    refine ⟨m98, (r96 (r97 (.done _))), h.fixed.update l98.stable ?_ l98.loaded rfl, l98.pc, ?_⟩
    · simp (disch := decide) only [m98,m97,m96,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs78,m98,m97,m96,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock78 (e : Boundary c p s) : Advances c p s (.g78) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 98) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m98 := t
  have l98 : Live c p s m98 98 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 98 (some (c.a.input + word 24,8)), event c.base 99 none, event c.base 100 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 32#64) < c.a.q.event 24 then .bad else .g81)
  split
  · rename_i hb
    have p98_10 : m98.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m98,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok98 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value98 : loadWord p m98 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns78_78  _seen _safe
    let m99 := advanceRegister c.base 98 m98 .x15 (c.a.q.event 24)
    obtain ⟨h98,l99⟩ := l98.load (j:=99) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok98 (e.readAligned _ _ ok98) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p98_10)) value98 put15 rfl (by decide) rfl
    have r98 : Recorded c (event c.base 98 (some (c.a.input+24,8))) m98 m99 := by
      apply h98.recorded
      change event c.base 98 ((m98.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p98_10]; rfl
    have p99_13 : m99.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m99,advance_known,advance_other,store_other,redirected,proceeded,m98,rev,rsz,h.fixed.stack]
    have ex99 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 99 m99) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4064
      (reg13 _ _ ((prepare_read (by decide)).trans p99_13)) (put16 _ _)
    have sub99 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4064 = a - 32#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4064#12) = -32#64 from rfl)
    rw [sub99] at ex99
    let m100 := advanceRegister c.base 99 m99 .x16 ((c.a.q.event 0 - 32#64))
    obtain ⟨h99,l100⟩ := l99.writeReg (j:=100) e .x16 ((c.a.q.event 0 - 32#64)) rfl (by decide) rfl ex99
    have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
    have p100_16 : m100.regs.get? .x16 = some ((c.a.q.event 0 - 32#64)) := by
      simp (disch := decide) only [m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p100_15 : m100.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run100 := (stepBranch (j:=278) (k:=101) e l100 712
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p100_16)) (reg15 _ _ ((prepare_read (by decide)).trans p100_15))).1
    have test100 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test100] at run100
    let m278 := redirect c.base 100 278 m100
    obtain ⟨h100,l278⟩ := l100.taken (j:=278) e run100
    have r100 : Recorded c (event c.base 100) m100 m278 := h100.recorded rfl
    refine ⟨m278, (r98 (r99 (r100 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p98_10 : m98.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m98,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok98 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value98 : loadWord p m98 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns78_78  _seen _safe
    let m99 := advanceRegister c.base 98 m98 .x15 (c.a.q.event 24)
    obtain ⟨h98,l99⟩ := l98.load (j:=99) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok98 (e.readAligned _ _ ok98) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p98_10)) value98 put15 rfl (by decide) rfl
    have r98 : Recorded c (event c.base 98 (some (c.a.input+24,8))) m98 m99 := by
      apply h98.recorded
      change event c.base 98 ((m98.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p98_10]; rfl
    have p99_13 : m99.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m99,advance_known,advance_other,store_other,redirected,proceeded,m98,rev,rsz,h.fixed.stack]
    have ex99 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 99 m99) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4064
      (reg13 _ _ ((prepare_read (by decide)).trans p99_13)) (put16 _ _)
    have sub99 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4064 = a - 32#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4064#12) = -32#64 from rfl)
    rw [sub99] at ex99
    let m100 := advanceRegister c.base 99 m99 .x16 ((c.a.q.event 0 - 32#64))
    obtain ⟨h99,l100⟩ := l99.writeReg (j:=100) e .x16 ((c.a.q.event 0 - 32#64)) rfl (by decide) rfl ex99
    have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
    have p100_16 : m100.regs.get? .x16 = some ((c.a.q.event 0 - 32#64)) := by
      simp (disch := decide) only [m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p100_15 : m100.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run100 := (stepBranch (j:=278) (k:=101) e l100 712
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p100_16)) (reg15 _ _ ((prepare_read (by decide)).trans p100_15))).1
    have test100 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test100] at run100
    let m101 := proceed c.base 100 m100
    obtain ⟨h100,l101⟩ := l100.fall (j:=101) e rfl run100
    have r100 : Recorded c (event c.base 100) m100 m101 := h100.recorded rfl
    refine ⟨m101, (r98 (r99 (r100 (.done _)))), h.fixed.update l101.stable ?_ l101.loaded rfl, l101.pc, ?_⟩
    · simp (disch := decide) only [m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs81,m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock81 (e : Boundary c p s) : Advances c p s (.g81) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 101) := h.pc
  have _regs : True := h.values
  let m101 := t
  have l101 : Live c p s m101 101 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 101 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 101 280 m101
  obtain ⟨h101,l280⟩ := stepJump (j:=280) e l101 716 rfl rfl
  have r101 : Recorded c (event c.base 101) m101 m280 := h101.recorded rfl
  refine ⟨m280, (r101 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m101,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m101,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock83 (e : Boundary c p s) : Advances c p s (.g83) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 102) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m102 := t
  have l102 : Live c p s m102 102 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 102 none, event c.base 103 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 11#64 then .g86 else .g84)
  split
  · rename_i hb
    have ex102 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 102 m102) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 11
      rfl (put5 _ _)
    let m103 := advanceRegister c.base 102 m102 .x5 (11#64)
    obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x5 (11#64) rfl (by decide) rfl ex102
    have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
    have p103_14 : m103.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m103,m102,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p103_5 : m103.regs.get? .x5 = some (11#64) := by
      simp (disch := decide) only [m103,m102,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run103 := (stepBranch (j:=105) (k:=104) e l103 8
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (11#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p103_14)) (reg5 _ _ ((prepare_read (by decide)).trans p103_5))).1
    have test103 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (11#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test103] at run103
    let m105 := redirect c.base 103 105 m103
    obtain ⟨h103,l105⟩ := l103.taken (j:=105) e run103
    have r103 : Recorded c (event c.base 103) m103 m105 := h103.recorded rfl
    refine ⟨m105, (r102 (r103 (.done _))), h.fixed.update l105.stable ?_ l105.loaded rfl, l105.pc, ?_⟩
    · simp (disch := decide) only [m105,m103,m102,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs86,m105,m103,m102,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex102 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 102 m102) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 11
      rfl (put5 _ _)
    let m103 := advanceRegister c.base 102 m102 .x5 (11#64)
    obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x5 (11#64) rfl (by decide) rfl ex102
    have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
    have p103_14 : m103.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m103,m102,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p103_5 : m103.regs.get? .x5 = some (11#64) := by
      simp (disch := decide) only [m103,m102,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run103 := (stepBranch (j:=105) (k:=104) e l103 8
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (11#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p103_14)) (reg5 _ _ ((prepare_read (by decide)).trans p103_5))).1
    have test103 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (11#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test103] at run103
    let m104 := proceed c.base 103 m103
    obtain ⟨h103,l104⟩ := l103.fall (j:=104) e rfl run103
    have r103 : Recorded c (event c.base 103) m103 m104 := h103.recorded rfl
    refine ⟨m104, (r102 (r103 (.done _))), h.fixed.update l104.stable ?_ l104.loaded rfl, l104.pc, ?_⟩
    · simp (disch := decide) only [m104,m103,m102,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs84,m104,m103,m102,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock84 (e : Boundary c p s) : Advances c p s (.g84) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 104) := h.pc
  have _regs : True := h.values
  let m104 := t
  have l104 : Live c p s m104 104 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 104 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 104 280 m104
  obtain ⟨h104,l280⟩ := stepJump (j:=280) e l104 704 rfl rfl
  have r104 : Recorded c (event c.base 104) m104 m280 := h104.recorded rfl
  refine ⟨m280, (r104 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m104,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m104,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock86 (e : Boundary c p s) : Advances c p s (.g86) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 105) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m105 := t
  have l105 : Live c p s m105 105 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 105 none, event c.base 106 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 12#64 then .g89 else .g87)
  split
  · rename_i hb
    have ex105 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 105 m105) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 12
      rfl (put5 _ _)
    let m106 := advanceRegister c.base 105 m105 .x5 (12#64)
    obtain ⟨h105,l106⟩ := l105.writeReg (j:=106) e .x5 (12#64) rfl (by decide) rfl ex105
    have r105 : Recorded c (event c.base 105) m105 m106 := h105.recorded rfl
    have p106_14 : m106.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p106_5 : m106.regs.get? .x5 = some (12#64) := by
      simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run106 := (stepBranch (j:=108) (k:=107) e l106 8
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (12#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p106_14)) (reg5 _ _ ((prepare_read (by decide)).trans p106_5))).1
    have test106 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (12#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test106] at run106
    let m108 := redirect c.base 106 108 m106
    obtain ⟨h106,l108⟩ := l106.taken (j:=108) e run106
    have r106 : Recorded c (event c.base 106) m106 m108 := h106.recorded rfl
    refine ⟨m108, (r105 (r106 (.done _))), h.fixed.update l108.stable ?_ l108.loaded rfl, l108.pc, ?_⟩
    · simp (disch := decide) only [m108,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs89,m108,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex105 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 105 m105) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 12
      rfl (put5 _ _)
    let m106 := advanceRegister c.base 105 m105 .x5 (12#64)
    obtain ⟨h105,l106⟩ := l105.writeReg (j:=106) e .x5 (12#64) rfl (by decide) rfl ex105
    have r105 : Recorded c (event c.base 105) m105 m106 := h105.recorded rfl
    have p106_14 : m106.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p106_5 : m106.regs.get? .x5 = some (12#64) := by
      simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run106 := (stepBranch (j:=108) (k:=107) e l106 8
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (12#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p106_14)) (reg5 _ _ ((prepare_read (by decide)).trans p106_5))).1
    have test106 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (12#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test106] at run106
    let m107 := proceed c.base 106 m106
    obtain ⟨h106,l107⟩ := l106.fall (j:=107) e rfl run106
    have r106 : Recorded c (event c.base 106) m106 m107 := h106.recorded rfl
    refine ⟨m107, (r105 (r106 (.done _))), h.fixed.update l107.stable ?_ l107.loaded rfl, l107.pc, ?_⟩
    · simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs87,m107,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock87 (e : Boundary c p s) : Advances c p s (.g87) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 107) := h.pc
  have _regs : True := h.values
  let m107 := t
  have l107 : Live c p s m107 107 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 107 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 107 280 m107
  obtain ⟨h107,l280⟩ := stepJump (j:=280) e l107 692 rfl rfl
  have r107 : Recorded c (event c.base 107) m107 m280 := h107.recorded rfl
  refine ⟨m280, (r107 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m107,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m107,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock89 (e : Boundary c p s) : Advances c p s (.g89) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 108) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m108 := t
  have l108 : Live c p s m108 108 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 108 none, event c.base 109 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 13#64 then .g97 else .g90)
  split
  · rename_i hb
    have ex108 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 108 m108) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 13
      rfl (put5 _ _)
    let m109 := advanceRegister c.base 108 m108 .x5 (13#64)
    obtain ⟨h108,l109⟩ := l108.writeReg (j:=109) e .x5 (13#64) rfl (by decide) rfl ex108
    have r108 : Recorded c (event c.base 108) m108 m109 := h108.recorded rfl
    have p109_14 : m109.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m109,m108,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p109_5 : m109.regs.get? .x5 = some (13#64) := by
      simp (disch := decide) only [m109,m108,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run109 := (stepBranch (j:=118) (k:=110) e l109 36
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (13#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p109_14)) (reg5 _ _ ((prepare_read (by decide)).trans p109_5))).1
    have test109 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (13#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test109] at run109
    let m118 := redirect c.base 109 118 m109
    obtain ⟨h109,l118⟩ := l109.taken (j:=118) e run109
    have r109 : Recorded c (event c.base 109) m109 m118 := h109.recorded rfl
    refine ⟨m118, (r108 (r109 (.done _))), h.fixed.update l118.stable ?_ l118.loaded rfl, l118.pc, ?_⟩
    · simp (disch := decide) only [m118,m109,m108,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs97,m118,m109,m108,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex108 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 108 m108) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 13
      rfl (put5 _ _)
    let m109 := advanceRegister c.base 108 m108 .x5 (13#64)
    obtain ⟨h108,l109⟩ := l108.writeReg (j:=109) e .x5 (13#64) rfl (by decide) rfl ex108
    have r108 : Recorded c (event c.base 108) m108 m109 := h108.recorded rfl
    have p109_14 : m109.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m109,m108,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p109_5 : m109.regs.get? .x5 = some (13#64) := by
      simp (disch := decide) only [m109,m108,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run109 := (stepBranch (j:=118) (k:=110) e l109 36
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (13#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p109_14)) (reg5 _ _ ((prepare_read (by decide)).trans p109_5))).1
    have test109 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (13#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test109] at run109
    let m110 := proceed c.base 109 m109
    obtain ⟨h109,l110⟩ := l109.fall (j:=110) e rfl run109
    have r109 : Recorded c (event c.base 109) m109 m110 := h109.recorded rfl
    refine ⟨m110, (r108 (r109 (.done _))), h.fixed.update l110.stable ?_ l110.loaded rfl, l110.pc, ?_⟩
    · simp (disch := decide) only [m110,m109,m108,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs90,m110,m109,m108,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock90 (e : Boundary c p s) : Advances c p s (.g90) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 110) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m110 := t
  have l110 : Live c p s m110 110 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 110 (some (c.a.input + word 16,8)), event c.base 111 none, event c.base 112 none] u ∧ AtGate c p s x u (if c.a.q.event 16 < 1#64 then .bad else .g92)
  split
  · rename_i hb
    have p110_10 : m110.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m110,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok110 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value110 : loadWord p m110 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns90_90  _seen _safe
    let m111 := advanceRegister c.base 110 m110 .x15 (c.a.q.event 16)
    obtain ⟨h110,l111⟩ := l110.load (j:=111) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok110 (e.readAligned _ _ ok110) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p110_10)) value110 put15 rfl (by decide) rfl
    have r110 : Recorded c (event c.base 110 (some (c.a.input+16,8))) m110 m111 := by
      apply h110.recorded
      change event c.base 110 ((m110.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p110_10]; rfl
    have ex111 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 111 m111) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m112 := advanceRegister c.base 111 m111 .x5 (1#64)
    obtain ⟨h111,l112⟩ := l111.writeReg (j:=112) e .x5 (1#64) rfl (by decide) rfl ex111
    have r111 : Recorded c (event c.base 111) m111 m112 := h111.recorded rfl
    have p112_15 : m112.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m112,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p112_5 : m112.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m112,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run112 := (stepBranch (j:=278) (k:=113) e l112 664
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 16) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p112_15)) (reg5 _ _ ((prepare_read (by decide)).trans p112_5))).1
    have test112 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 16) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test112] at run112
    let m278 := redirect c.base 112 278 m112
    obtain ⟨h112,l278⟩ := l112.taken (j:=278) e run112
    have r112 : Recorded c (event c.base 112) m112 m278 := h112.recorded rfl
    refine ⟨m278, (r110 (r111 (r112 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m112,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m112,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p110_10 : m110.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m110,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok110 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value110 : loadWord p m110 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns90_90  _seen _safe
    let m111 := advanceRegister c.base 110 m110 .x15 (c.a.q.event 16)
    obtain ⟨h110,l111⟩ := l110.load (j:=111) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok110 (e.readAligned _ _ ok110) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p110_10)) value110 put15 rfl (by decide) rfl
    have r110 : Recorded c (event c.base 110 (some (c.a.input+16,8))) m110 m111 := by
      apply h110.recorded
      change event c.base 110 ((m110.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p110_10]; rfl
    have ex111 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 111 m111) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m112 := advanceRegister c.base 111 m111 .x5 (1#64)
    obtain ⟨h111,l112⟩ := l111.writeReg (j:=112) e .x5 (1#64) rfl (by decide) rfl ex111
    have r111 : Recorded c (event c.base 111) m111 m112 := h111.recorded rfl
    have p112_15 : m112.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m112,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p112_5 : m112.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m112,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run112 := (stepBranch (j:=278) (k:=113) e l112 664
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 16) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p112_15)) (reg5 _ _ ((prepare_read (by decide)).trans p112_5))).1
    have test112 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 16) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test112] at run112
    let m113 := proceed c.base 112 m112
    obtain ⟨h112,l113⟩ := l112.fall (j:=113) e rfl run112
    have r112 : Recorded c (event c.base 112) m112 m113 := h112.recorded rfl
    refine ⟨m113, (r110 (r111 (r112 (.done _)))), h.fixed.update l113.stable ?_ l113.loaded rfl, l113.pc, ?_⟩
    · simp (disch := decide) only [m113,m112,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs92,m113,m112,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock92 (e : Boundary c p s) : Advances c p s (.g92) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 113) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m113 := t
  have l113 : Live c p s m113 113 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 113 none, event c.base 114 none] u ∧ AtGate c p s x u (if c.a.q.event 16 ≥ 257#64 then .bad else .g93)
  split
  · rename_i hb
    have ex113 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 113 m113) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m114 := advanceRegister c.base 113 m113 .x5 (257#64)
    obtain ⟨h113,l114⟩ := l113.writeReg (j:=114) e .x5 (257#64) rfl (by decide) rfl ex113
    have r113 : Recorded c (event c.base 113) m113 m114 := h113.recorded rfl
    have p114_15 : m114.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p114_5 : m114.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run114 := (stepBranch (j:=278) (k:=115) e l114 656
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p114_15)) (reg5 _ _ ((prepare_read (by decide)).trans p114_5))).1
    have test114 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (257#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test114] at run114
    let m278 := redirect c.base 114 278 m114
    obtain ⟨h114,l278⟩ := l114.taken (j:=278) e run114
    have r114 : Recorded c (event c.base 114) m114 m278 := h114.recorded rfl
    refine ⟨m278, (r113 (r114 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex113 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 113 m113) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m114 := advanceRegister c.base 113 m113 .x5 (257#64)
    obtain ⟨h113,l114⟩ := l113.writeReg (j:=114) e .x5 (257#64) rfl (by decide) rfl ex113
    have r113 : Recorded c (event c.base 113) m113 m114 := h113.recorded rfl
    have p114_15 : m114.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p114_5 : m114.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run114 := (stepBranch (j:=278) (k:=115) e l114 656
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p114_15)) (reg5 _ _ ((prepare_read (by decide)).trans p114_5))).1
    have test114 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (257#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test114] at run114
    let m115 := proceed c.base 114 m114
    obtain ⟨h114,l115⟩ := l114.fall (j:=115) e rfl run114
    have r114 : Recorded c (event c.base 114) m114 m115 := h114.recorded rfl
    refine ⟨m115, (r113 (r114 (.done _))), h.fixed.update l115.stable ?_ l115.loaded rfl, l115.pc, ?_⟩
    · simp (disch := decide) only [m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs93,m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
