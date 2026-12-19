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

theorem advanceBlock0 (e : Boundary c p s) : Advances c p s (.g0) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 2) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x11 = some (c.a.bound) ∧ t.regs.get? .x12 = some (c.a.state) := h.values
  rcases _regs with ⟨rev,rextent,rstate⟩
  let m2 := t
  have l2 : Live c p s m2 2 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 2 (some (c.a.bound,8)), event c.base 3 none, event c.base 4 none] u ∧ AtGate c p s x u (if c.a.q.extent < 16#64 then .bad else .g2)
  split
  · rename_i hb
    have p2_11 : m2.regs.get? .x11 = some (c.a.bound) := by
      simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,rev,rextent,rstate,h.fixed.stack]
    have ok2 : c.access (c.a.bound) 8 := (.inl ⟨rfl, .inr (.inl rfl)⟩)
    have value2 : loadWord p m2 (c.a.bound) = c.a.q.extent := by
      exact h.fixed.inputs.extent
    let m3 := advanceRegister c.base 2 m2 .x15 (c.a.q.extent)
    obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.a.bound) (a:=c.a.bound) (word:=c.a.q.extent) e
      (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok2 (e.readAligned _ _ ok2) (by change c.a.bound + 0#64 = _; simp)
      (reg11 _ _ ((prepare_read (by decide)).trans p2_11)) value2 put15 rfl (by decide) rfl
    have r2 : Recorded c (event c.base 2 (some (c.a.bound,8))) m2 m3 := by
      apply h2.recorded
      change event c.base 2 ((m2.regs.get? .x11).map fun a => (a+0#64,8)) = _
      rw [p2_11]; simp
    have ex3 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 3 m3) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 16
      rfl (put5 _ _)
    let m4 := advanceRegister c.base 3 m3 .x5 (16#64)
    obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x5 (16#64) rfl (by decide) rfl ex3
    have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
    have p4_15 : m4.regs.get? .x15 = some (c.a.q.extent) := by
      simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,rev,rextent,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p4_5 : m4.regs.get? .x5 = some (16#64) := by
      simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,rev,rextent,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run4 := (stepBranch (j:=278) (k:=5) e l4 1096
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.extent) (16#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p4_15)) (reg5 _ _ ((prepare_read (by decide)).trans p4_5))).1
    have test4 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.extent) (16#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test4] at run4
    let m278 := redirect c.base 4 278 m4
    obtain ⟨h4,l278⟩ := l4.taken (j:=278) e run4
    have r4 : Recorded c (event c.base 4) m4 m278 := h4.recorded rfl
    refine ⟨m278, (r2 (r3 (r4 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,rev,rextent,rstate,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,rev,rextent,rstate,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p2_11 : m2.regs.get? .x11 = some (c.a.bound) := by
      simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,rev,rextent,rstate,h.fixed.stack]
    have ok2 : c.access (c.a.bound) 8 := (.inl ⟨rfl, .inr (.inl rfl)⟩)
    have value2 : loadWord p m2 (c.a.bound) = c.a.q.extent := by
      exact h.fixed.inputs.extent
    let m3 := advanceRegister c.base 2 m2 .x15 (c.a.q.extent)
    obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.a.bound) (a:=c.a.bound) (word:=c.a.q.extent) e
      (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok2 (e.readAligned _ _ ok2) (by change c.a.bound + 0#64 = _; simp)
      (reg11 _ _ ((prepare_read (by decide)).trans p2_11)) value2 put15 rfl (by decide) rfl
    have r2 : Recorded c (event c.base 2 (some (c.a.bound,8))) m2 m3 := by
      apply h2.recorded
      change event c.base 2 ((m2.regs.get? .x11).map fun a => (a+0#64,8)) = _
      rw [p2_11]; simp
    have ex3 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 3 m3) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 16
      rfl (put5 _ _)
    let m4 := advanceRegister c.base 3 m3 .x5 (16#64)
    obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x5 (16#64) rfl (by decide) rfl ex3
    have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
    have p4_15 : m4.regs.get? .x15 = some (c.a.q.extent) := by
      simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,rev,rextent,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p4_5 : m4.regs.get? .x5 = some (16#64) := by
      simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,rev,rextent,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run4 := (stepBranch (j:=278) (k:=5) e l4 1096
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.extent) (16#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p4_15)) (reg5 _ _ ((prepare_read (by decide)).trans p4_5))).1
    have test4 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.extent) (16#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test4] at run4
    let m5 := proceed c.base 4 m4
    obtain ⟨h4,l5⟩ := l4.fall (j:=5) e rfl run4
    have r4 : Recorded c (event c.base 4) m4 m5 := h4.recorded rfl
    refine ⟨m5, (r2 (r3 (r4 (.done _)))), h.fixed.update l5.stable ?_ l5.loaded rfl, l5.pc, ?_⟩
    · simp (disch := decide) only [m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,rev,rextent,rstate,h.fixed.stack]
    simp (disch := decide) only [regs2,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,rev,rextent,rstate,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock2 (e : Boundary c p s) : Advances c p s (.g2) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 5) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.extent) := h.values
  rcases _regs with ⟨rev,rstate,rv⟩
  let m5 := t
  have l5 : Live c p s m5 5 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 5 (some (c.a.input + word 0,8)), event c.base 6 none] u ∧ AtGate c p s x u (if c.a.q.extent < c.a.q.event 0 then .bad else .g4)
  rw [show c.a.input + word 0 = c.a.input by simp [word]]
  split
  · rename_i hb
    have p5_10 : m5.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m5,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack]
    have ok5 : c.access (c.a.input) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨0, _safe, by decide, by simp [word]⟩))⟩)
    have value5 : loadWord p m5 (c.a.input) = c.a.q.event 0 := by
      simpa [word] using h.fixed.inputs.owns2_2  _seen _safe
    let m6 := advanceRegister c.base 5 m5 .x13 (c.a.q.event 0)
    obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.a.input) (a:=c.a.input) (word:=c.a.q.event 0) e
      (.Regidx 10) (.Regidx 13) 0 .x13 id rfl ok5 (e.readAligned _ _ ok5) (by change c.a.input + 0#64 = _; simp)
      (reg10 _ _ ((prepare_read (by decide)).trans p5_10)) value5 put13 rfl (by decide) rfl
    have r5 : Recorded c (event c.base 5 (some (c.a.input,8))) m5 m6 := by
      apply h5.recorded
      change event c.base 5 ((m5.regs.get? .x10).map fun a => (a+0#64,8)) = _
      rw [p5_10]; simp
    have p6_15 : m6.regs.get? .x15 = some (c.a.q.extent) := by
      simp (disch := decide) only [m6,m5,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p6_13 : m6.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m6,m5,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run6 := (stepBranch (j:=278) (k:=7) e l6 1088
      (.Regidx 15) (.Regidx 13) .BLTU (c.a.q.extent) (c.a.q.event 0) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p6_15)) (reg13 _ _ ((prepare_read (by decide)).trans p6_13))).1
    have test6 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.extent) (c.a.q.event 0) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test6] at run6
    let m278 := redirect c.base 6 278 m6
    obtain ⟨h6,l278⟩ := l6.taken (j:=278) e run6
    have r6 : Recorded c (event c.base 6) m6 m278 := h6.recorded rfl
    refine ⟨m278, (r5 (r6 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m6,m5,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m6,m5,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p5_10 : m5.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m5,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack]
    have ok5 : c.access (c.a.input) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨0, _safe, by decide, by simp [word]⟩))⟩)
    have value5 : loadWord p m5 (c.a.input) = c.a.q.event 0 := by
      simpa [word] using h.fixed.inputs.owns2_2  _seen _safe
    let m6 := advanceRegister c.base 5 m5 .x13 (c.a.q.event 0)
    obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.a.input) (a:=c.a.input) (word:=c.a.q.event 0) e
      (.Regidx 10) (.Regidx 13) 0 .x13 id rfl ok5 (e.readAligned _ _ ok5) (by change c.a.input + 0#64 = _; simp)
      (reg10 _ _ ((prepare_read (by decide)).trans p5_10)) value5 put13 rfl (by decide) rfl
    have r5 : Recorded c (event c.base 5 (some (c.a.input,8))) m5 m6 := by
      apply h5.recorded
      change event c.base 5 ((m5.regs.get? .x10).map fun a => (a+0#64,8)) = _
      rw [p5_10]; simp
    have p6_15 : m6.regs.get? .x15 = some (c.a.q.extent) := by
      simp (disch := decide) only [m6,m5,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p6_13 : m6.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m6,m5,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run6 := (stepBranch (j:=278) (k:=7) e l6 1088
      (.Regidx 15) (.Regidx 13) .BLTU (c.a.q.extent) (c.a.q.event 0) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p6_15)) (reg13 _ _ ((prepare_read (by decide)).trans p6_13))).1
    have test6 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.extent) (c.a.q.event 0) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test6] at run6
    let m7 := proceed c.base 6 m6
    obtain ⟨h6,l7⟩ := l6.fall (j:=7) e rfl run6
    have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
    refine ⟨m7, (r5 (r6 (.done _))), h.fixed.update l7.stable ?_ l7.loaded rfl, l7.pc, ?_⟩
    · simp (disch := decide) only [m7,m6,m5,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack]
    simp (disch := decide) only [regs4,m7,m6,m5,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock4 (e : Boundary c p s) : Advances c p s (.g4) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 7) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m7 := t
  have l7 : Live c p s m7 7 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 7 none, event c.base 8 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 24#64 then .bad else .g5)
  split
  · rename_i hb
    have ex7 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 7 m7) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 24
      rfl (put5 _ _)
    let m8 := advanceRegister c.base 7 m7 .x5 (24#64)
    obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x5 (24#64) rfl (by decide) rfl ex7
    have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
    have p8_13 : m8.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m8,m7,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p8_5 : m8.regs.get? .x5 = some (24#64) := by
      simp (disch := decide) only [m8,m7,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run8 := (stepBranch (j:=278) (k:=9) e l8 1080
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (24#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p8_13)) (reg5 _ _ ((prepare_read (by decide)).trans p8_5))).1
    have test8 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (24#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test8] at run8
    let m278 := redirect c.base 8 278 m8
    obtain ⟨h8,l278⟩ := l8.taken (j:=278) e run8
    have r8 : Recorded c (event c.base 8) m8 m278 := h8.recorded rfl
    refine ⟨m278, (r7 (r8 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m8,m7,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m8,m7,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex7 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 7 m7) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 24
      rfl (put5 _ _)
    let m8 := advanceRegister c.base 7 m7 .x5 (24#64)
    obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x5 (24#64) rfl (by decide) rfl ex7
    have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
    have p8_13 : m8.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m8,m7,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p8_5 : m8.regs.get? .x5 = some (24#64) := by
      simp (disch := decide) only [m8,m7,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run8 := (stepBranch (j:=278) (k:=9) e l8 1080
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (24#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p8_13)) (reg5 _ _ ((prepare_read (by decide)).trans p8_5))).1
    have test8 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (24#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test8] at run8
    let m9 := proceed c.base 8 m8
    obtain ⟨h8,l9⟩ := l8.fall (j:=9) e rfl run8
    have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
    refine ⟨m9, (r7 (r8 (.done _))), h.fixed.update l9.stable ?_ l9.loaded rfl, l9.pc, ?_⟩
    · simp (disch := decide) only [m9,m8,m7,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs5,m9,m8,m7,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock5 (e : Boundary c p s) : Advances c p s (.g5) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 9) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m9 := t
  have l9 : Live c p s m9 9 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 9 none, event c.base 10 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 &&& 7#64) ≠ 0#64 then .bad else .g7)
  split
  · rename_i hb
    have p9_13 : m9.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m9,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ex9 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 9 m9) _ (.Regidx 13) (.Regidx 15) .ANDI (c.a.q.event 0) 7
      (reg13 _ _ ((prepare_read (by decide)).trans p9_13)) (put15 _ _)
    let m10 := advanceRegister c.base 9 m9 .x15 ((c.a.q.event 0 &&& 7#64))
    obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x15 ((c.a.q.event 0 &&& 7#64)) rfl (by decide) rfl ex9
    have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
    have p10_15 : m10.regs.get? .x15 = some ((c.a.q.event 0 &&& 7#64)) := by
      simp (disch := decide) only [m10,m9,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run10 := (stepBranch (j:=278) (k:=11) e l10 1072
      (.Regidx 15) (.Regidx 0) .BNE ((c.a.q.event 0 &&& 7#64)) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p10_15)) rfl).1
    have test10 : BehaviourPenalty.RISCV64.branchTaken .BNE ((c.a.q.event 0 &&& 7#64)) (0#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test10] at run10
    let m278 := redirect c.base 10 278 m10
    obtain ⟨h10,l278⟩ := l10.taken (j:=278) e run10
    have r10 : Recorded c (event c.base 10) m10 m278 := h10.recorded rfl
    refine ⟨m278, (r9 (r10 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m10,m9,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m10,m9,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p9_13 : m9.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m9,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ex9 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 9 m9) _ (.Regidx 13) (.Regidx 15) .ANDI (c.a.q.event 0) 7
      (reg13 _ _ ((prepare_read (by decide)).trans p9_13)) (put15 _ _)
    let m10 := advanceRegister c.base 9 m9 .x15 ((c.a.q.event 0 &&& 7#64))
    obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x15 ((c.a.q.event 0 &&& 7#64)) rfl (by decide) rfl ex9
    have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
    have p10_15 : m10.regs.get? .x15 = some ((c.a.q.event 0 &&& 7#64)) := by
      simp (disch := decide) only [m10,m9,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run10 := (stepBranch (j:=278) (k:=11) e l10 1072
      (.Regidx 15) (.Regidx 0) .BNE ((c.a.q.event 0 &&& 7#64)) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p10_15)) rfl).1
    have test10 : BehaviourPenalty.RISCV64.branchTaken .BNE ((c.a.q.event 0 &&& 7#64)) (0#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test10] at run10
    let m11 := proceed c.base 10 m10
    obtain ⟨h10,l11⟩ := l10.fall (j:=11) e rfl run10
    have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
    refine ⟨m11, (r9 (r10 (.done _))), h.fixed.update l11.stable ?_ l11.loaded rfl, l11.pc, ?_⟩
    · simp (disch := decide) only [m11,m10,m9,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs7,m11,m10,m9,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock7 (e : Boundary c p s) : Advances c p s (.g7) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 11) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m11 := t
  have l11 : Live c p s m11 11 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 11 (some (c.a.input + word 8,8))] u ∧ AtGate c p s x u (.g9)
  have p11_10 : m11.regs.get? .x10 = some (c.a.input) := by
    simp (disch := decide) only [m11,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
  have ok11 : c.access (c.a.input+8) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨8, _safe, by decide, rfl⟩))⟩)
  have value11 : loadWord p m11 (c.a.input+8) = c.a.q.event 8 := by
    exact h.fixed.inputs.owns7_7  _seen _safe
  let m12 := advanceRegister c.base 11 m11 .x14 (c.a.q.event 8)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.a.input) (a:=c.a.input+8) (word:=c.a.q.event 8) e
    (.Regidx 10) (.Regidx 14) 8 .x14 id rfl ok11 (e.readAligned _ _ ok11) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p11_10)) value11 put14 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.a.input+8,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x10).map fun a => (a+8#64,8)) = _
    rw [p11_10]; rfl
  refine ⟨m12, (r11 (.done _)), h.fixed.update l12.stable ?_ l12.loaded rfl, l12.pc, ?_⟩
  · simp (disch := decide) only [m12,m11,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
  simp (disch := decide) only [regs9,m12,m11,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock9 (e : Boundary c p s) : Advances c p s (.g9) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 12) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m12 := t
  have l12 : Live c p s m12 12 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 12 none, event c.base 13 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 1#64 then .g13 else .g10)
  split
  · rename_i hb
    have ex12 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 12 m12) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m13 := advanceRegister c.base 12 m12 .x5 (1#64)
    obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x5 (1#64) rfl (by decide) rfl ex12
    have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
    have p13_14 : m13.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m13,m12,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p13_5 : m13.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m13,m12,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run13 := (stepBranch (j:=17) (k:=14) e l13 16
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (1#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p13_14)) (reg5 _ _ ((prepare_read (by decide)).trans p13_5))).1
    have test13 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (1#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test13] at run13
    let m17 := redirect c.base 13 17 m13
    obtain ⟨h13,l17⟩ := l13.taken (j:=17) e run13
    have r13 : Recorded c (event c.base 13) m13 m17 := h13.recorded rfl
    refine ⟨m17, (r12 (r13 (.done _))), h.fixed.update l17.stable ?_ l17.loaded rfl, l17.pc, ?_⟩
    · simp (disch := decide) only [m17,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs13,m17,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex12 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 12 m12) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m13 := advanceRegister c.base 12 m12 .x5 (1#64)
    obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x5 (1#64) rfl (by decide) rfl ex12
    have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
    have p13_14 : m13.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m13,m12,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p13_5 : m13.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m13,m12,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run13 := (stepBranch (j:=17) (k:=14) e l13 16
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (1#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p13_14)) (reg5 _ _ ((prepare_read (by decide)).trans p13_5))).1
    have test13 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (1#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test13] at run13
    let m14 := proceed c.base 13 m13
    obtain ⟨h13,l14⟩ := l13.fall (j:=14) e rfl run13
    have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
    refine ⟨m14, (r12 (r13 (.done _))), h.fixed.update l14.stable ?_ l14.loaded rfl, l14.pc, ?_⟩
    · simp (disch := decide) only [m14,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs10,m14,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock10 (e : Boundary c p s) : Advances c p s (.g10) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 14) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m14 := t
  have l14 : Live c p s m14 14 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 14 none, event c.base 15 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 56#64 then .bad else .g11)
  split
  · rename_i hb
    have ex14 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 14 m14) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 56
      rfl (put5 _ _)
    let m15 := advanceRegister c.base 14 m14 .x5 (56#64)
    obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x5 (56#64) rfl (by decide) rfl ex14
    have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
    have p15_13 : m15.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m15,m14,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p15_5 : m15.regs.get? .x5 = some (56#64) := by
      simp (disch := decide) only [m15,m14,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run15 := (stepBranch (j:=278) (k:=16) e l15 1052
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (56#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p15_13)) (reg5 _ _ ((prepare_read (by decide)).trans p15_5))).1
    have test15 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (56#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test15] at run15
    let m278 := redirect c.base 15 278 m15
    obtain ⟨h15,l278⟩ := l15.taken (j:=278) e run15
    have r15 : Recorded c (event c.base 15) m15 m278 := h15.recorded rfl
    refine ⟨m278, (r14 (r15 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex14 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 14 m14) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 56
      rfl (put5 _ _)
    let m15 := advanceRegister c.base 14 m14 .x5 (56#64)
    obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x5 (56#64) rfl (by decide) rfl ex14
    have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
    have p15_13 : m15.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m15,m14,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p15_5 : m15.regs.get? .x5 = some (56#64) := by
      simp (disch := decide) only [m15,m14,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run15 := (stepBranch (j:=278) (k:=16) e l15 1052
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (56#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p15_13)) (reg5 _ _ ((prepare_read (by decide)).trans p15_5))).1
    have test15 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (56#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test15] at run15
    let m16 := proceed c.base 15 m15
    obtain ⟨h15,l16⟩ := l15.fall (j:=16) e rfl run15
    have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
    refine ⟨m16, (r14 (r15 (.done _))), h.fixed.update l16.stable ?_ l16.loaded rfl, l16.pc, ?_⟩
    · simp (disch := decide) only [m16,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs11,m16,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock11 (e : Boundary c p s) : Advances c p s (.g11) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 16) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) := h.values
  have rev := _regs
  let m16 := t
  have l16 : Live c p s m16 16 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 16 none] u ∧ AtGate c p s x u (.address)
  let m282 := redirect c.base 16 282 m16
  obtain ⟨h16,l282⟩ := stepJump (j:=282) e l16 1064 rfl rfl
  have r16 : Recorded c (event c.base 16) m16 m282 := h16.recorded rfl
  refine ⟨m282, (r16 (.done _)), h.fixed.update l282.stable ?_ l282.loaded rfl, l282.pc, ?_⟩
  · simp (disch := decide) only [m282,m16,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
  simp (disch := decide) only [regs227,m282,m16,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock13 (e : Boundary c p s) : Advances c p s (.g13) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 17) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m17 := t
  have l17 : Live c p s m17 17 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 17 none, event c.base 18 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 2#64 then .g16 else .g14)
  split
  · rename_i hb
    have ex17 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 17 m17) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
      rfl (put5 _ _)
    let m18 := advanceRegister c.base 17 m17 .x5 (2#64)
    obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x5 (2#64) rfl (by decide) rfl ex17
    have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
    have p18_14 : m18.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p18_5 : m18.regs.get? .x5 = some (2#64) := by
      simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run18 := (stepBranch (j:=20) (k:=19) e l18 8
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (2#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p18_14)) (reg5 _ _ ((prepare_read (by decide)).trans p18_5))).1
    have test18 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (2#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test18] at run18
    let m20 := redirect c.base 18 20 m18
    obtain ⟨h18,l20⟩ := l18.taken (j:=20) e run18
    have r18 : Recorded c (event c.base 18) m18 m20 := h18.recorded rfl
    refine ⟨m20, (r17 (r18 (.done _))), h.fixed.update l20.stable ?_ l20.loaded rfl, l20.pc, ?_⟩
    · simp (disch := decide) only [m20,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs16,m20,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex17 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 17 m17) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
      rfl (put5 _ _)
    let m18 := advanceRegister c.base 17 m17 .x5 (2#64)
    obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x5 (2#64) rfl (by decide) rfl ex17
    have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
    have p18_14 : m18.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p18_5 : m18.regs.get? .x5 = some (2#64) := by
      simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run18 := (stepBranch (j:=20) (k:=19) e l18 8
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (2#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p18_14)) (reg5 _ _ ((prepare_read (by decide)).trans p18_5))).1
    have test18 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (2#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test18] at run18
    let m19 := proceed c.base 18 m18
    obtain ⟨h18,l19⟩ := l18.fall (j:=19) e rfl run18
    have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
    refine ⟨m19, (r17 (r18 (.done _))), h.fixed.update l19.stable ?_ l19.loaded rfl, l19.pc, ?_⟩
    · simp (disch := decide) only [m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs14,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock14 (e : Boundary c p s) : Advances c p s (.g14) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 19) := h.pc
  have _regs : True := h.values
  let m19 := t
  have l19 : Live c p s m19 19 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 19 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 19 280 m19
  obtain ⟨h19,l280⟩ := stepJump (j:=280) e l19 1044 rfl rfl
  have r19 : Recorded c (event c.base 19) m19 m280 := h19.recorded rfl
  refine ⟨m280, (r19 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m19,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m19,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock16 (e : Boundary c p s) : Advances c p s (.g16) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 20) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m20 := t
  have l20 : Live c p s m20 20 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 20 none, event c.base 21 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 3#64 then .g20 else .g17)
  split
  · rename_i hb
    have ex20 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 20 m20) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
      rfl (put5 _ _)
    let m21 := advanceRegister c.base 20 m20 .x5 (3#64)
    obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x5 (3#64) rfl (by decide) rfl ex20
    have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
    have p21_14 : m21.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m21,m20,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p21_5 : m21.regs.get? .x5 = some (3#64) := by
      simp (disch := decide) only [m21,m20,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run21 := (stepBranch (j:=25) (k:=22) e l21 16
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (3#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p21_14)) (reg5 _ _ ((prepare_read (by decide)).trans p21_5))).1
    have test21 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (3#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test21] at run21
    let m25 := redirect c.base 21 25 m21
    obtain ⟨h21,l25⟩ := l21.taken (j:=25) e run21
    have r21 : Recorded c (event c.base 21) m21 m25 := h21.recorded rfl
    refine ⟨m25, (r20 (r21 (.done _))), h.fixed.update l25.stable ?_ l25.loaded rfl, l25.pc, ?_⟩
    · simp (disch := decide) only [m25,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs20,m25,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex20 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 20 m20) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
      rfl (put5 _ _)
    let m21 := advanceRegister c.base 20 m20 .x5 (3#64)
    obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x5 (3#64) rfl (by decide) rfl ex20
    have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
    have p21_14 : m21.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m21,m20,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p21_5 : m21.regs.get? .x5 = some (3#64) := by
      simp (disch := decide) only [m21,m20,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run21 := (stepBranch (j:=25) (k:=22) e l21 16
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (3#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p21_14)) (reg5 _ _ ((prepare_read (by decide)).trans p21_5))).1
    have test21 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (3#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test21] at run21
    let m22 := proceed c.base 21 m21
    obtain ⟨h21,l22⟩ := l21.fall (j:=22) e rfl run21
    have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
    refine ⟨m22, (r20 (r21 (.done _))), h.fixed.update l22.stable ?_ l22.loaded rfl, l22.pc, ?_⟩
    · simp (disch := decide) only [m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs17,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
