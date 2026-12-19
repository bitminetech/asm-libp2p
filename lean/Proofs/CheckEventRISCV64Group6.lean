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

theorem advanceBlock110 (e : Boundary c p s) : Advances c p s (.g110) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 137) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m137 := t
  have l137 : Live c p s m137 137 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 137 (some (c.a.input + word 56,8)), event c.base 138 none, event c.base 139 none] u ∧ AtGate c p s x u (if c.a.q.event 56 < 1#64 then .bad else .g112)
  split
  · rename_i hb
    have p137_10 : m137.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m137,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok137 : c.access (c.a.input+56) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨56, _safe, by decide, rfl⟩))⟩)
    have value137 : loadWord p m137 (c.a.input+56) = c.a.q.event 56 := by
      exact h.fixed.inputs.owns110_110  _seen _safe
    let m138 := advanceRegister c.base 137 m137 .x15 (c.a.q.event 56)
    obtain ⟨h137,l138⟩ := l137.load (j:=138) (ptr:=c.a.input) (a:=c.a.input+56) (word:=c.a.q.event 56) e
      (.Regidx 10) (.Regidx 15) 56 .x15 id rfl ok137 (e.readAligned _ _ ok137) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p137_10)) value137 put15 rfl (by decide) rfl
    have r137 : Recorded c (event c.base 137 (some (c.a.input+56,8))) m137 m138 := by
      apply h137.recorded
      change event c.base 137 ((m137.regs.get? .x10).map fun a => (a+56#64,8)) = _
      rw [p137_10]; rfl
    have ex138 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 138 m138) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m139 := advanceRegister c.base 138 m138 .x5 (1#64)
    obtain ⟨h138,l139⟩ := l138.writeReg (j:=139) e .x5 (1#64) rfl (by decide) rfl ex138
    have r138 : Recorded c (event c.base 138) m138 m139 := h138.recorded rfl
    have p139_15 : m139.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p139_5 : m139.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run139 := (stepBranch (j:=278) (k:=140) e l139 556
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 56) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p139_15)) (reg5 _ _ ((prepare_read (by decide)).trans p139_5))).1
    have test139 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 56) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test139] at run139
    let m278 := redirect c.base 139 278 m139
    obtain ⟨h139,l278⟩ := l139.taken (j:=278) e run139
    have r139 : Recorded c (event c.base 139) m139 m278 := h139.recorded rfl
    refine ⟨m278, (r137 (r138 (r139 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p137_10 : m137.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m137,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok137 : c.access (c.a.input+56) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨56, _safe, by decide, rfl⟩))⟩)
    have value137 : loadWord p m137 (c.a.input+56) = c.a.q.event 56 := by
      exact h.fixed.inputs.owns110_110  _seen _safe
    let m138 := advanceRegister c.base 137 m137 .x15 (c.a.q.event 56)
    obtain ⟨h137,l138⟩ := l137.load (j:=138) (ptr:=c.a.input) (a:=c.a.input+56) (word:=c.a.q.event 56) e
      (.Regidx 10) (.Regidx 15) 56 .x15 id rfl ok137 (e.readAligned _ _ ok137) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p137_10)) value137 put15 rfl (by decide) rfl
    have r137 : Recorded c (event c.base 137 (some (c.a.input+56,8))) m137 m138 := by
      apply h137.recorded
      change event c.base 137 ((m137.regs.get? .x10).map fun a => (a+56#64,8)) = _
      rw [p137_10]; rfl
    have ex138 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 138 m138) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m139 := advanceRegister c.base 138 m138 .x5 (1#64)
    obtain ⟨h138,l139⟩ := l138.writeReg (j:=139) e .x5 (1#64) rfl (by decide) rfl ex138
    have r138 : Recorded c (event c.base 138) m138 m139 := h138.recorded rfl
    have p139_15 : m139.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p139_5 : m139.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run139 := (stepBranch (j:=278) (k:=140) e l139 556
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 56) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p139_15)) (reg5 _ _ ((prepare_read (by decide)).trans p139_5))).1
    have test139 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 56) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test139] at run139
    let m140 := proceed c.base 139 m139
    obtain ⟨h139,l140⟩ := l139.fall (j:=140) e rfl run139
    have r139 : Recorded c (event c.base 139) m139 m140 := h139.recorded rfl
    refine ⟨m140, (r137 (r138 (r139 (.done _)))), h.fixed.update l140.stable ?_ l140.loaded rfl, l140.pc, ?_⟩
    · simp (disch := decide) only [m140,m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs112,m140,m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock112 (e : Boundary c p s) : Advances c p s (.g112) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 140) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 56) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rv⟩
  let m140 := t
  have l140 : Live c p s m140 140 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 140 none, event c.base 141 none] u ∧ AtGate c p s x u (if c.a.q.event 56 ≥ 257#64 then .bad else .g113)
  split
  · rename_i hb
    have ex140 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 140 m140) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m141 := advanceRegister c.base 140 m140 .x5 (257#64)
    obtain ⟨h140,l141⟩ := l140.writeReg (j:=141) e .x5 (257#64) rfl (by decide) rfl ex140
    have r140 : Recorded c (event c.base 140) m140 m141 := h140.recorded rfl
    have p141_15 : m141.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m141,m140,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p141_5 : m141.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m141,m140,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run141 := (stepBranch (j:=278) (k:=142) e l141 548
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 56) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p141_15)) (reg5 _ _ ((prepare_read (by decide)).trans p141_5))).1
    have test141 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 56) (257#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test141] at run141
    let m278 := redirect c.base 141 278 m141
    obtain ⟨h141,l278⟩ := l141.taken (j:=278) e run141
    have r141 : Recorded c (event c.base 141) m141 m278 := h141.recorded rfl
    refine ⟨m278, (r140 (r141 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex140 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 140 m140) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m141 := advanceRegister c.base 140 m140 .x5 (257#64)
    obtain ⟨h140,l141⟩ := l140.writeReg (j:=141) e .x5 (257#64) rfl (by decide) rfl ex140
    have r140 : Recorded c (event c.base 140) m140 m141 := h140.recorded rfl
    have p141_15 : m141.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m141,m140,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p141_5 : m141.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m141,m140,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run141 := (stepBranch (j:=278) (k:=142) e l141 548
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 56) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p141_15)) (reg5 _ _ ((prepare_read (by decide)).trans p141_5))).1
    have test141 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 56) (257#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test141] at run141
    let m142 := proceed c.base 141 m141
    obtain ⟨h141,l142⟩ := l141.fall (j:=142) e rfl run141
    have r141 : Recorded c (event c.base 141) m141 m142 := h141.recorded rfl
    refine ⟨m142, (r140 (r141 (.done _))), h.fixed.update l142.stable ?_ l142.loaded rfl, l142.pc, ?_⟩
    · simp (disch := decide) only [m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs113,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock113 (e : Boundary c p s) : Advances c p s (.g113) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 142) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 56) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rv⟩
  let m142 := t
  have l142 : Live c p s m142 142 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 142 none, event c.base 143 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 72#64) < c.a.q.event 56 then .bad else .g115)
  split
  · rename_i hb
    have p142_13 : m142.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m142,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    have ex142 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 142 m142) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4024
      (reg13 _ _ ((prepare_read (by decide)).trans p142_13)) (put16 _ _)
    have sub142 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4024 = a - 72#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4024#12) = -72#64 from rfl)
    rw [sub142] at ex142
    let m143 := advanceRegister c.base 142 m142 .x16 ((c.a.q.event 0 - 72#64))
    obtain ⟨h142,l143⟩ := l142.writeReg (j:=143) e .x16 ((c.a.q.event 0 - 72#64)) rfl (by decide) rfl ex142
    have r142 : Recorded c (event c.base 142) m142 m143 := h142.recorded rfl
    have p143_16 : m143.regs.get? .x16 = some ((c.a.q.event 0 - 72#64)) := by
      simp (disch := decide) only [m143,m142,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p143_15 : m143.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m143,m142,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run143 := (stepBranch (j:=278) (k:=144) e l143 540
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 72#64)) (c.a.q.event 56) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p143_16)) (reg15 _ _ ((prepare_read (by decide)).trans p143_15))).1
    have test143 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 72#64)) (c.a.q.event 56) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test143] at run143
    let m278 := redirect c.base 143 278 m143
    obtain ⟨h143,l278⟩ := l143.taken (j:=278) e run143
    have r143 : Recorded c (event c.base 143) m143 m278 := h143.recorded rfl
    refine ⟨m278, (r142 (r143 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m143,m142,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m143,m142,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p142_13 : m142.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m142,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    have ex142 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 142 m142) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4024
      (reg13 _ _ ((prepare_read (by decide)).trans p142_13)) (put16 _ _)
    have sub142 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4024 = a - 72#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4024#12) = -72#64 from rfl)
    rw [sub142] at ex142
    let m143 := advanceRegister c.base 142 m142 .x16 ((c.a.q.event 0 - 72#64))
    obtain ⟨h142,l143⟩ := l142.writeReg (j:=143) e .x16 ((c.a.q.event 0 - 72#64)) rfl (by decide) rfl ex142
    have r142 : Recorded c (event c.base 142) m142 m143 := h142.recorded rfl
    have p143_16 : m143.regs.get? .x16 = some ((c.a.q.event 0 - 72#64)) := by
      simp (disch := decide) only [m143,m142,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p143_15 : m143.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m143,m142,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run143 := (stepBranch (j:=278) (k:=144) e l143 540
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 72#64)) (c.a.q.event 56) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p143_16)) (reg15 _ _ ((prepare_read (by decide)).trans p143_15))).1
    have test143 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 72#64)) (c.a.q.event 56) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test143] at run143
    let m144 := proceed c.base 143 m143
    obtain ⟨h143,l144⟩ := l143.fall (j:=144) e rfl run143
    have r143 : Recorded c (event c.base 143) m143 m144 := h143.recorded rfl
    refine ⟨m144, (r142 (r143 (.done _))), h.fixed.update l144.stable ?_ l144.loaded rfl, l144.pc, ?_⟩
    · simp (disch := decide) only [m144,m143,m142,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs115,m144,m143,m142,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock115 (e : Boundary c p s) : Advances c p s (.g115) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 144) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.event 56) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - 72#64)) := h.values
  rcases _regs with ⟨rev,rstate,rv,rroom⟩
  let m144 := t
  have l144 : Live c p s m144 144 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 144 none, event c.base 145 none, event c.base 146 (some (c.a.state + word 696,8)), event c.base 147 (some (c.a.input + word 64,8)), event c.base 148 none] u ∧ AtGate c p s x u (if c.a.q.state 696 < c.a.q.event 64 then .bad else .g120)
  split
  · rename_i hb
    have p144_16 : m144.regs.get? .x16 = some ((c.a.q.event 0 - 72#64)) := by
      simp (disch := decide) only [m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack]
    have p144_15 : m144.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack]
    have ex144 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 144 m144) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB ((c.a.q.event 0 - 72#64)) (c.a.q.event 56)
      (reg16 _ _ ((prepare_read (by decide)).trans p144_16)) (reg15 _ _ ((prepare_read (by decide)).trans p144_15)) (put16 _ _)
    let m145 := advanceRegister c.base 144 m144 .x16 (((c.a.q.event 0 - 72#64) - c.a.q.event 56))
    obtain ⟨h144,l145⟩ := l144.writeReg (j:=145) e .x16 (((c.a.q.event 0 - 72#64) - c.a.q.event 56)) rfl (by decide) rfl ex144
    have r144 : Recorded c (event c.base 144) m144 m145 := h144.recorded rfl
    have p145_16 : m145.regs.get? .x16 = some (((c.a.q.event 0 - 72#64) - c.a.q.event 56)) := by
      simp (disch := decide) only [m145,advance_known,advance_other,store_other,redirected,proceeded,m144,rev,rstate,rv,rroom,h.fixed.stack]
    have ex145 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 145 m145) _ (.Regidx 16) (.Regidx 16) .ANDI (((c.a.q.event 0 - 72#64) - c.a.q.event 56)) 4088
      (reg16 _ _ ((prepare_read (by decide)).trans p145_16)) (put16 _ _)
    let m146 := advanceRegister c.base 145 m145 .x16 ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64))
    obtain ⟨h145,l146⟩ := l145.writeReg (j:=146) e .x16 ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64)) rfl (by decide) rfl ex145
    have r145 : Recorded c (event c.base 145) m145 m146 := h145.recorded rfl
    have p146_12 : m146.regs.get? .x12 = some (c.a.state) := by
      simp (disch := decide) only [m146,advance_known,advance_other,store_other,redirected,proceeded,m145,m144,rev,rstate,rv,rroom,h.fixed.stack]
    have ok146 : c.access (c.a.state+696) 8 := (.inl ⟨rfl, .inr (.inr (.inr ⟨696, by decide, by decide, rfl⟩))⟩)
    have value146 : loadWord p m146 (c.a.state+696) = c.a.q.state 696 := by
      exact h.fixed.inputs.owns115_117  _seen _safe
    let m147 := advanceRegister c.base 146 m146 .x17 (c.a.q.state 696)
    obtain ⟨h146,l147⟩ := l146.load (j:=147) (ptr:=c.a.state) (a:=c.a.state+696) (word:=c.a.q.state 696) e
      (.Regidx 12) (.Regidx 17) 696 .x17 id rfl ok146 (e.readAligned _ _ ok146) rfl
      (reg12 _ _ ((prepare_read (by decide)).trans p146_12)) value146 put17 rfl (by decide) rfl
    have r146 : Recorded c (event c.base 146 (some (c.a.state+696,8))) m146 m147 := by
      apply h146.recorded
      change event c.base 146 ((m146.regs.get? .x12).map fun a => (a+696#64,8)) = _
      rw [p146_12]; rfl
    have p147_10 : m147.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m147,advance_known,advance_other,store_other,redirected,proceeded,m146,m145,m144,rev,rstate,rv,rroom,h.fixed.stack]
    have ok147 : c.access (c.a.input+64) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨64, _safe, by decide, rfl⟩))⟩)
    have value147 : loadWord p m147 (c.a.input+64) = c.a.q.event 64 := by
      exact h.fixed.inputs.owns115_118  _seen _safe
    let m148 := advanceRegister c.base 147 m147 .x15 (c.a.q.event 64)
    obtain ⟨h147,l148⟩ := l147.load (j:=148) (ptr:=c.a.input) (a:=c.a.input+64) (word:=c.a.q.event 64) e
      (.Regidx 10) (.Regidx 15) 64 .x15 id rfl ok147 (e.readAligned _ _ ok147) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p147_10)) value147 put15 rfl (by decide) rfl
    have r147 : Recorded c (event c.base 147 (some (c.a.input+64,8))) m147 m148 := by
      apply h147.recorded
      change event c.base 147 ((m147.regs.get? .x10).map fun a => (a+64#64,8)) = _
      rw [p147_10]; rfl
    have p148_17 : m148.regs.get? .x17 = some (c.a.q.state 696) := by
      simp (disch := decide) only [m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p148_15 : m148.regs.get? .x15 = some (c.a.q.event 64) := by
      simp (disch := decide) only [m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run148 := (stepBranch (j:=278) (k:=149) e l148 520
      (.Regidx 17) (.Regidx 15) .BLTU (c.a.q.state 696) (c.a.q.event 64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p148_17)) (reg15 _ _ ((prepare_read (by decide)).trans p148_15))).1
    have test148 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.state 696) (c.a.q.event 64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test148] at run148
    let m278 := redirect c.base 148 278 m148
    obtain ⟨h148,l278⟩ := l148.taken (j:=278) e run148
    have r148 : Recorded c (event c.base 148) m148 m278 := h148.recorded rfl
    refine ⟨m278, (r144 (r145 (r146 (r147 (r148 (.done _)))))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p144_16 : m144.regs.get? .x16 = some ((c.a.q.event 0 - 72#64)) := by
      simp (disch := decide) only [m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack]
    have p144_15 : m144.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack]
    have ex144 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 144 m144) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB ((c.a.q.event 0 - 72#64)) (c.a.q.event 56)
      (reg16 _ _ ((prepare_read (by decide)).trans p144_16)) (reg15 _ _ ((prepare_read (by decide)).trans p144_15)) (put16 _ _)
    let m145 := advanceRegister c.base 144 m144 .x16 (((c.a.q.event 0 - 72#64) - c.a.q.event 56))
    obtain ⟨h144,l145⟩ := l144.writeReg (j:=145) e .x16 (((c.a.q.event 0 - 72#64) - c.a.q.event 56)) rfl (by decide) rfl ex144
    have r144 : Recorded c (event c.base 144) m144 m145 := h144.recorded rfl
    have p145_16 : m145.regs.get? .x16 = some (((c.a.q.event 0 - 72#64) - c.a.q.event 56)) := by
      simp (disch := decide) only [m145,advance_known,advance_other,store_other,redirected,proceeded,m144,rev,rstate,rv,rroom,h.fixed.stack]
    have ex145 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 145 m145) _ (.Regidx 16) (.Regidx 16) .ANDI (((c.a.q.event 0 - 72#64) - c.a.q.event 56)) 4088
      (reg16 _ _ ((prepare_read (by decide)).trans p145_16)) (put16 _ _)
    let m146 := advanceRegister c.base 145 m145 .x16 ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64))
    obtain ⟨h145,l146⟩ := l145.writeReg (j:=146) e .x16 ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64)) rfl (by decide) rfl ex145
    have r145 : Recorded c (event c.base 145) m145 m146 := h145.recorded rfl
    have p146_12 : m146.regs.get? .x12 = some (c.a.state) := by
      simp (disch := decide) only [m146,advance_known,advance_other,store_other,redirected,proceeded,m145,m144,rev,rstate,rv,rroom,h.fixed.stack]
    have ok146 : c.access (c.a.state+696) 8 := (.inl ⟨rfl, .inr (.inr (.inr ⟨696, by decide, by decide, rfl⟩))⟩)
    have value146 : loadWord p m146 (c.a.state+696) = c.a.q.state 696 := by
      exact h.fixed.inputs.owns115_117  _seen _safe
    let m147 := advanceRegister c.base 146 m146 .x17 (c.a.q.state 696)
    obtain ⟨h146,l147⟩ := l146.load (j:=147) (ptr:=c.a.state) (a:=c.a.state+696) (word:=c.a.q.state 696) e
      (.Regidx 12) (.Regidx 17) 696 .x17 id rfl ok146 (e.readAligned _ _ ok146) rfl
      (reg12 _ _ ((prepare_read (by decide)).trans p146_12)) value146 put17 rfl (by decide) rfl
    have r146 : Recorded c (event c.base 146 (some (c.a.state+696,8))) m146 m147 := by
      apply h146.recorded
      change event c.base 146 ((m146.regs.get? .x12).map fun a => (a+696#64,8)) = _
      rw [p146_12]; rfl
    have p147_10 : m147.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m147,advance_known,advance_other,store_other,redirected,proceeded,m146,m145,m144,rev,rstate,rv,rroom,h.fixed.stack]
    have ok147 : c.access (c.a.input+64) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨64, _safe, by decide, rfl⟩))⟩)
    have value147 : loadWord p m147 (c.a.input+64) = c.a.q.event 64 := by
      exact h.fixed.inputs.owns115_118  _seen _safe
    let m148 := advanceRegister c.base 147 m147 .x15 (c.a.q.event 64)
    obtain ⟨h147,l148⟩ := l147.load (j:=148) (ptr:=c.a.input) (a:=c.a.input+64) (word:=c.a.q.event 64) e
      (.Regidx 10) (.Regidx 15) 64 .x15 id rfl ok147 (e.readAligned _ _ ok147) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p147_10)) value147 put15 rfl (by decide) rfl
    have r147 : Recorded c (event c.base 147 (some (c.a.input+64,8))) m147 m148 := by
      apply h147.recorded
      change event c.base 147 ((m147.regs.get? .x10).map fun a => (a+64#64,8)) = _
      rw [p147_10]; rfl
    have p148_17 : m148.regs.get? .x17 = some (c.a.q.state 696) := by
      simp (disch := decide) only [m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p148_15 : m148.regs.get? .x15 = some (c.a.q.event 64) := by
      simp (disch := decide) only [m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run148 := (stepBranch (j:=278) (k:=149) e l148 520
      (.Regidx 17) (.Regidx 15) .BLTU (c.a.q.state 696) (c.a.q.event 64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p148_17)) (reg15 _ _ ((prepare_read (by decide)).trans p148_15))).1
    have test148 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.state 696) (c.a.q.event 64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test148] at run148
    let m149 := proceed c.base 148 m148
    obtain ⟨h148,l149⟩ := l148.fall (j:=149) e rfl run148
    have r148 : Recorded c (event c.base 148) m148 m149 := h148.recorded rfl
    refine ⟨m149, (r144 (r145 (r146 (r147 (r148 (.done _)))))), h.fixed.update l149.stable ?_ l149.loaded rfl, l149.pc, ?_⟩
    · simp (disch := decide) only [m149,m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack]
    simp (disch := decide) only [regs120,m149,m148,m147,m146,m145,m144,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock120 (e : Boundary c p s) : Advances c p s (.g120) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 149) := h.pc
  have _regs : t.regs.get? .x15 = some (c.a.q.event 64) ∧ t.regs.get? .x16 = some ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 0xfffffffffffffff8#64)) := h.values
  rcases _regs with ⟨rv,rroom⟩
  let m149 := t
  have l149 : Live c p s m149 149 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 149 none] u ∧ AtGate c p s x u (if (((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64) < c.a.q.event 64 then .bad else .g121)
  split
  · rename_i hb
    have p149_16 : m149.regs.get? .x16 = some ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m149,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p149_15 : m149.regs.get? .x15 = some (c.a.q.event 64) := by
      simp (disch := decide) only [m149,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run149 := (stepBranch (j:=278) (k:=150) e l149 516
      (.Regidx 16) (.Regidx 15) .BLTU ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64)) (c.a.q.event 64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p149_16)) (reg15 _ _ ((prepare_read (by decide)).trans p149_15))).1
    have test149 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64)) (c.a.q.event 64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test149] at run149
    let m278 := redirect c.base 149 278 m149
    obtain ⟨h149,l278⟩ := l149.taken (j:=278) e run149
    have r149 : Recorded c (event c.base 149) m149 m278 := h149.recorded rfl
    refine ⟨m278, (r149 (.done _)), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m149,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m149,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p149_16 : m149.regs.get? .x16 = some ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m149,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p149_15 : m149.regs.get? .x15 = some (c.a.q.event 64) := by
      simp (disch := decide) only [m149,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run149 := (stepBranch (j:=278) (k:=150) e l149 516
      (.Regidx 16) (.Regidx 15) .BLTU ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64)) (c.a.q.event 64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p149_16)) (reg15 _ _ ((prepare_read (by decide)).trans p149_15))).1
    have test149 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 18446744073709551608#64)) (c.a.q.event 64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test149] at run149
    let m150 := proceed c.base 149 m149
    obtain ⟨h149,l150⟩ := l149.fall (j:=150) e rfl run149
    have r149 : Recorded c (event c.base 149) m149 m150 := h149.recorded rfl
    refine ⟨m150, (r149 (.done _)), h.fixed.update l150.stable ?_ l150.loaded rfl, l150.pc, ?_⟩
    · simp (disch := decide) only [m150,m149,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack]
    simp (disch := decide) only [regs121,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock121 (e : Boundary c p s) : Advances c p s (.g121) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 150) := h.pc
  have _regs : True := h.values
  let m150 := t
  have l150 : Live c p s m150 150 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 150 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 150 280 m150
  obtain ⟨h150,l280⟩ := stepJump (j:=280) e l150 520 rfl rfl
  have r150 : Recorded c (event c.base 150) m150 m280 := h150.recorded rfl
  refine ⟨m280, (r150 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m150,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m150,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock123 (e : Boundary c p s) : Advances c p s (.g123) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 151) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m151 := t
  have l151 : Live c p s m151 151 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 151 none, event c.base 152 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 16#64 then .g130 else .g124)
  split
  · rename_i hb
    have ex151 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 151 m151) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 16
      rfl (put5 _ _)
    let m152 := advanceRegister c.base 151 m151 .x5 (16#64)
    obtain ⟨h151,l152⟩ := l151.writeReg (j:=152) e .x5 (16#64) rfl (by decide) rfl ex151
    have r151 : Recorded c (event c.base 151) m151 m152 := h151.recorded rfl
    have p152_14 : m152.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m152,m151,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p152_5 : m152.regs.get? .x5 = some (16#64) := by
      simp (disch := decide) only [m152,m151,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run152 := (stepBranch (j:=161) (k:=153) e l152 36
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (16#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p152_14)) (reg5 _ _ ((prepare_read (by decide)).trans p152_5))).1
    have test152 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (16#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test152] at run152
    let m161 := redirect c.base 152 161 m152
    obtain ⟨h152,l161⟩ := l152.taken (j:=161) e run152
    have r152 : Recorded c (event c.base 152) m152 m161 := h152.recorded rfl
    refine ⟨m161, (r151 (r152 (.done _))), h.fixed.update l161.stable ?_ l161.loaded rfl, l161.pc, ?_⟩
    · simp (disch := decide) only [m161,m152,m151,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs130,m161,m152,m151,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex151 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 151 m151) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 16
      rfl (put5 _ _)
    let m152 := advanceRegister c.base 151 m151 .x5 (16#64)
    obtain ⟨h151,l152⟩ := l151.writeReg (j:=152) e .x5 (16#64) rfl (by decide) rfl ex151
    have r151 : Recorded c (event c.base 151) m151 m152 := h151.recorded rfl
    have p152_14 : m152.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m152,m151,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p152_5 : m152.regs.get? .x5 = some (16#64) := by
      simp (disch := decide) only [m152,m151,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run152 := (stepBranch (j:=161) (k:=153) e l152 36
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (16#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p152_14)) (reg5 _ _ ((prepare_read (by decide)).trans p152_5))).1
    have test152 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (16#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test152] at run152
    let m153 := proceed c.base 152 m152
    obtain ⟨h152,l153⟩ := l152.fall (j:=153) e rfl run152
    have r152 : Recorded c (event c.base 152) m152 m153 := h152.recorded rfl
    refine ⟨m153, (r151 (r152 (.done _))), h.fixed.update l153.stable ?_ l153.loaded rfl, l153.pc, ?_⟩
    · simp (disch := decide) only [m153,m152,m151,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs124,m153,m152,m151,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock124 (e : Boundary c p s) : Advances c p s (.g124) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 153) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m153 := t
  have l153 : Live c p s m153 153 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 153 none, event c.base 154 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 64#64 then .bad else .g125)
  split
  · rename_i hb
    have ex153 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 153 m153) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 64
      rfl (put5 _ _)
    let m154 := advanceRegister c.base 153 m153 .x5 (64#64)
    obtain ⟨h153,l154⟩ := l153.writeReg (j:=154) e .x5 (64#64) rfl (by decide) rfl ex153
    have r153 : Recorded c (event c.base 153) m153 m154 := h153.recorded rfl
    have p154_13 : m154.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m154,m153,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p154_5 : m154.regs.get? .x5 = some (64#64) := by
      simp (disch := decide) only [m154,m153,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run154 := (stepBranch (j:=278) (k:=155) e l154 496
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (64#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p154_13)) (reg5 _ _ ((prepare_read (by decide)).trans p154_5))).1
    have test154 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (64#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test154] at run154
    let m278 := redirect c.base 154 278 m154
    obtain ⟨h154,l278⟩ := l154.taken (j:=278) e run154
    have r154 : Recorded c (event c.base 154) m154 m278 := h154.recorded rfl
    refine ⟨m278, (r153 (r154 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m154,m153,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m154,m153,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex153 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 153 m153) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 64
      rfl (put5 _ _)
    let m154 := advanceRegister c.base 153 m153 .x5 (64#64)
    obtain ⟨h153,l154⟩ := l153.writeReg (j:=154) e .x5 (64#64) rfl (by decide) rfl ex153
    have r153 : Recorded c (event c.base 153) m153 m154 := h153.recorded rfl
    have p154_13 : m154.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m154,m153,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p154_5 : m154.regs.get? .x5 = some (64#64) := by
      simp (disch := decide) only [m154,m153,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run154 := (stepBranch (j:=278) (k:=155) e l154 496
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (64#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p154_13)) (reg5 _ _ ((prepare_read (by decide)).trans p154_5))).1
    have test154 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (64#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test154] at run154
    let m155 := proceed c.base 154 m154
    obtain ⟨h154,l155⟩ := l154.fall (j:=155) e rfl run154
    have r154 : Recorded c (event c.base 154) m154 m155 := h154.recorded rfl
    refine ⟨m155, (r153 (r154 (.done _))), h.fixed.update l155.stable ?_ l155.loaded rfl, l155.pc, ?_⟩
    · simp (disch := decide) only [m155,m154,m153,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs125,m155,m154,m153,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock125 (e : Boundary c p s) : Advances c p s (.g125) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 155) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) := h.values
  have rev := _regs
  let m155 := t
  have l155 : Live c p s m155 155 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 155 (some (c.a.input + word 24,8)), event c.base 156 none, event c.base 157 none] u ∧ AtGate c p s x u (if c.a.q.event 24 < 1#64 then .bad else .g127)
  split
  · rename_i hb
    have p155_10 : m155.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m155,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
    have ok155 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value155 : loadWord p m155 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns125_125  _seen _safe
    let m156 := advanceRegister c.base 155 m155 .x15 (c.a.q.event 24)
    obtain ⟨h155,l156⟩ := l155.load (j:=156) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok155 (e.readAligned _ _ ok155) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p155_10)) value155 put15 rfl (by decide) rfl
    have r155 : Recorded c (event c.base 155 (some (c.a.input+24,8))) m155 m156 := by
      apply h155.recorded
      change event c.base 155 ((m155.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p155_10]; rfl
    have ex156 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 156 m156) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m157 := advanceRegister c.base 156 m156 .x5 (1#64)
    obtain ⟨h156,l157⟩ := l156.writeReg (j:=157) e .x5 (1#64) rfl (by decide) rfl ex156
    have r156 : Recorded c (event c.base 156) m156 m157 := h156.recorded rfl
    have p157_15 : m157.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p157_5 : m157.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run157 := (stepBranch (j:=278) (k:=158) e l157 484
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 24) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p157_15)) (reg5 _ _ ((prepare_read (by decide)).trans p157_5))).1
    have test157 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 24) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test157] at run157
    let m278 := redirect c.base 157 278 m157
    obtain ⟨h157,l278⟩ := l157.taken (j:=278) e run157
    have r157 : Recorded c (event c.base 157) m157 m278 := h157.recorded rfl
    refine ⟨m278, (r155 (r156 (r157 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p155_10 : m155.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m155,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
    have ok155 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value155 : loadWord p m155 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns125_125  _seen _safe
    let m156 := advanceRegister c.base 155 m155 .x15 (c.a.q.event 24)
    obtain ⟨h155,l156⟩ := l155.load (j:=156) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok155 (e.readAligned _ _ ok155) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p155_10)) value155 put15 rfl (by decide) rfl
    have r155 : Recorded c (event c.base 155 (some (c.a.input+24,8))) m155 m156 := by
      apply h155.recorded
      change event c.base 155 ((m155.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p155_10]; rfl
    have ex156 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 156 m156) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m157 := advanceRegister c.base 156 m156 .x5 (1#64)
    obtain ⟨h156,l157⟩ := l156.writeReg (j:=157) e .x5 (1#64) rfl (by decide) rfl ex156
    have r156 : Recorded c (event c.base 156) m156 m157 := h156.recorded rfl
    have p157_15 : m157.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p157_5 : m157.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run157 := (stepBranch (j:=278) (k:=158) e l157 484
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 24) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p157_15)) (reg5 _ _ ((prepare_read (by decide)).trans p157_5))).1
    have test157 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 24) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test157] at run157
    let m158 := proceed c.base 157 m157
    obtain ⟨h157,l158⟩ := l157.fall (j:=158) e rfl run157
    have r157 : Recorded c (event c.base 157) m157 m158 := h157.recorded rfl
    refine ⟨m158, (r155 (r156 (r157 (.done _)))), h.fixed.update l158.stable ?_ l158.loaded rfl, l158.pc, ?_⟩
    · simp (disch := decide) only [m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
    simp (disch := decide) only [regs127,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock127 (e : Boundary c p s) : Advances c p s (.g127) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 158) := h.pc
  have _regs : t.regs.get? .x15 = some (c.a.q.event 24) := h.values
  have rv := _regs
  let m158 := t
  have l158 : Live c p s m158 158 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 158 none, event c.base 159 none] u ∧ AtGate c p s x u (if c.a.q.event 24 ≥ 33#64 then .bad else .g128)
  split
  · rename_i hb
    have ex158 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 158 m158) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 33
      rfl (put5 _ _)
    let m159 := advanceRegister c.base 158 m158 .x5 (33#64)
    obtain ⟨h158,l159⟩ := l158.writeReg (j:=159) e .x5 (33#64) rfl (by decide) rfl ex158
    have r158 : Recorded c (event c.base 158) m158 m159 := h158.recorded rfl
    have p159_15 : m159.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m159,m158,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p159_5 : m159.regs.get? .x5 = some (33#64) := by
      simp (disch := decide) only [m159,m158,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run159 := (stepBranch (j:=278) (k:=160) e l159 476
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (33#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p159_15)) (reg5 _ _ ((prepare_read (by decide)).trans p159_5))).1
    have test159 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (33#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test159] at run159
    let m278 := redirect c.base 159 278 m159
    obtain ⟨h159,l278⟩ := l159.taken (j:=278) e run159
    have r159 : Recorded c (event c.base 159) m159 m278 := h159.recorded rfl
    refine ⟨m278, (r158 (r159 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex158 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 158 m158) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 33
      rfl (put5 _ _)
    let m159 := advanceRegister c.base 158 m158 .x5 (33#64)
    obtain ⟨h158,l159⟩ := l158.writeReg (j:=159) e .x5 (33#64) rfl (by decide) rfl ex158
    have r158 : Recorded c (event c.base 158) m158 m159 := h158.recorded rfl
    have p159_15 : m159.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m159,m158,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p159_5 : m159.regs.get? .x5 = some (33#64) := by
      simp (disch := decide) only [m159,m158,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run159 := (stepBranch (j:=278) (k:=160) e l159 476
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (33#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p159_15)) (reg5 _ _ ((prepare_read (by decide)).trans p159_5))).1
    have test159 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (33#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test159] at run159
    let m160 := proceed c.base 159 m159
    obtain ⟨h159,l160⟩ := l159.fall (j:=160) e rfl run159
    have r159 : Recorded c (event c.base 159) m159 m160 := h159.recorded rfl
    refine ⟨m160, (r158 (r159 (.done _))), h.fixed.update l160.stable ?_ l160.loaded rfl, l160.pc, ?_⟩
    · simp (disch := decide) only [m160,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack]
    simp (disch := decide) only [regs128,m160,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock128 (e : Boundary c p s) : Advances c p s (.g128) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 160) := h.pc
  have _regs : True := h.values
  let m160 := t
  have l160 : Live c p s m160 160 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 160 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 160 280 m160
  obtain ⟨h160,l280⟩ := stepJump (j:=280) e l160 480 rfl rfl
  have r160 : Recorded c (event c.base 160) m160 m280 := h160.recorded rfl
  refine ⟨m280, (r160 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m160,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m160,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
