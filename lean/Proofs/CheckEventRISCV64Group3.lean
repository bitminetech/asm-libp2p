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

theorem advanceBlock51 (e : Boundary c p s) : Advances c p s (.g51) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 64) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m64 := t
  have l64 : Live c p s m64 64 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 64 none, event c.base 65 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 9#64 then .g76 else .g52)
  split
  · rename_i hb
    have ex64 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 64 m64) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 9
      rfl (put5 _ _)
    let m65 := advanceRegister c.base 64 m64 .x5 (9#64)
    obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x5 (9#64) rfl (by decide) rfl ex64
    have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
    have p65_14 : m65.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p65_5 : m65.regs.get? .x5 = some (9#64) := by
      simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run65 := (stepBranch (j:=94) (k:=66) e l65 116
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (9#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p65_14)) (reg5 _ _ ((prepare_read (by decide)).trans p65_5))).1
    have test65 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (9#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test65] at run65
    let m94 := redirect c.base 65 94 m65
    obtain ⟨h65,l94⟩ := l65.taken (j:=94) e run65
    have r65 : Recorded c (event c.base 65) m65 m94 := h65.recorded rfl
    refine ⟨m94, (r64 (r65 (.done _))), h.fixed.update l94.stable ?_ l94.loaded rfl, l94.pc, ?_⟩
    · simp (disch := decide) only [m94,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs76,m94,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex64 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 64 m64) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 9
      rfl (put5 _ _)
    let m65 := advanceRegister c.base 64 m64 .x5 (9#64)
    obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x5 (9#64) rfl (by decide) rfl ex64
    have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
    have p65_14 : m65.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p65_5 : m65.regs.get? .x5 = some (9#64) := by
      simp (disch := decide) only [m65,m64,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run65 := (stepBranch (j:=94) (k:=66) e l65 116
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (9#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p65_14)) (reg5 _ _ ((prepare_read (by decide)).trans p65_5))).1
    have test65 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (9#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test65] at run65
    let m66 := proceed c.base 65 m65
    obtain ⟨h65,l66⟩ := l65.fall (j:=66) e rfl run65
    have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
    refine ⟨m66, (r64 (r65 (.done _))), h.fixed.update l66.stable ?_ l66.loaded rfl, l66.pc, ?_⟩
    · simp (disch := decide) only [m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs52,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock52 (e : Boundary c p s) : Advances c p s (.g52) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 66) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m66 := t
  have l66 : Live c p s m66 66 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 66 none, event c.base 67 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 40#64 then .bad else .g53)
  split
  · rename_i hb
    have ex66 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 66 m66) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 40
      rfl (put5 _ _)
    let m67 := advanceRegister c.base 66 m66 .x5 (40#64)
    obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x5 (40#64) rfl (by decide) rfl ex66
    have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
    have p67_13 : m67.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p67_5 : m67.regs.get? .x5 = some (40#64) := by
      simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run67 := (stepBranch (j:=278) (k:=68) e l67 844
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (40#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p67_13)) (reg5 _ _ ((prepare_read (by decide)).trans p67_5))).1
    have test67 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (40#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test67] at run67
    let m278 := redirect c.base 67 278 m67
    obtain ⟨h67,l278⟩ := l67.taken (j:=278) e run67
    have r67 : Recorded c (event c.base 67) m67 m278 := h67.recorded rfl
    refine ⟨m278, (r66 (r67 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex66 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 66 m66) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 40
      rfl (put5 _ _)
    let m67 := advanceRegister c.base 66 m66 .x5 (40#64)
    obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x5 (40#64) rfl (by decide) rfl ex66
    have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
    have p67_13 : m67.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p67_5 : m67.regs.get? .x5 = some (40#64) := by
      simp (disch := decide) only [m67,m66,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run67 := (stepBranch (j:=278) (k:=68) e l67 844
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (40#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p67_13)) (reg5 _ _ ((prepare_read (by decide)).trans p67_5))).1
    have test67 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (40#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test67] at run67
    let m68 := proceed c.base 67 m67
    obtain ⟨h67,l68⟩ := l67.fall (j:=68) e rfl run67
    have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
    refine ⟨m68, (r66 (r67 (.done _))), h.fixed.update l68.stable ?_ l68.loaded rfl, l68.pc, ?_⟩
    · simp (disch := decide) only [m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs53,m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock53 (e : Boundary c p s) : Advances c p s (.g53) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 68) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m68 := t
  have l68 : Live c p s m68 68 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 68 (some (c.a.input + word 32,8)), event c.base 69 none, event c.base 70 none] u ∧ AtGate c p s x u (if c.a.q.event 32 < 1#64 then .bad else .g55)
  split
  · rename_i hb
    have p68_10 : m68.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m68,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok68 : c.access (c.a.input+32) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨32, _safe, by decide, rfl⟩))⟩)
    have value68 : loadWord p m68 (c.a.input+32) = c.a.q.event 32 := by
      exact h.fixed.inputs.owns53_53  _seen _safe
    let m69 := advanceRegister c.base 68 m68 .x15 (c.a.q.event 32)
    obtain ⟨h68,l69⟩ := l68.load (j:=69) (ptr:=c.a.input) (a:=c.a.input+32) (word:=c.a.q.event 32) e
      (.Regidx 10) (.Regidx 15) 32 .x15 id rfl ok68 (e.readAligned _ _ ok68) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p68_10)) value68 put15 rfl (by decide) rfl
    have r68 : Recorded c (event c.base 68 (some (c.a.input+32,8))) m68 m69 := by
      apply h68.recorded
      change event c.base 68 ((m68.regs.get? .x10).map fun a => (a+32#64,8)) = _
      rw [p68_10]; rfl
    have ex69 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 69 m69) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m70 := advanceRegister c.base 69 m69 .x5 (1#64)
    obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x5 (1#64) rfl (by decide) rfl ex69
    have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
    have p70_15 : m70.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p70_5 : m70.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run70 := (stepBranch (j:=278) (k:=71) e l70 832
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 32) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p70_15)) (reg5 _ _ ((prepare_read (by decide)).trans p70_5))).1
    have test70 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 32) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test70] at run70
    let m278 := redirect c.base 70 278 m70
    obtain ⟨h70,l278⟩ := l70.taken (j:=278) e run70
    have r70 : Recorded c (event c.base 70) m70 m278 := h70.recorded rfl
    refine ⟨m278, (r68 (r69 (r70 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p68_10 : m68.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m68,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok68 : c.access (c.a.input+32) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨32, _safe, by decide, rfl⟩))⟩)
    have value68 : loadWord p m68 (c.a.input+32) = c.a.q.event 32 := by
      exact h.fixed.inputs.owns53_53  _seen _safe
    let m69 := advanceRegister c.base 68 m68 .x15 (c.a.q.event 32)
    obtain ⟨h68,l69⟩ := l68.load (j:=69) (ptr:=c.a.input) (a:=c.a.input+32) (word:=c.a.q.event 32) e
      (.Regidx 10) (.Regidx 15) 32 .x15 id rfl ok68 (e.readAligned _ _ ok68) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p68_10)) value68 put15 rfl (by decide) rfl
    have r68 : Recorded c (event c.base 68 (some (c.a.input+32,8))) m68 m69 := by
      apply h68.recorded
      change event c.base 68 ((m68.regs.get? .x10).map fun a => (a+32#64,8)) = _
      rw [p68_10]; rfl
    have ex69 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 69 m69) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m70 := advanceRegister c.base 69 m69 .x5 (1#64)
    obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x5 (1#64) rfl (by decide) rfl ex69
    have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
    have p70_15 : m70.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p70_5 : m70.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run70 := (stepBranch (j:=278) (k:=71) e l70 832
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 32) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p70_15)) (reg5 _ _ ((prepare_read (by decide)).trans p70_5))).1
    have test70 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 32) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test70] at run70
    let m71 := proceed c.base 70 m70
    obtain ⟨h70,l71⟩ := l70.fall (j:=71) e rfl run70
    have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
    refine ⟨m71, (r68 (r69 (r70 (.done _)))), h.fixed.update l71.stable ?_ l71.loaded rfl, l71.pc, ?_⟩
    · simp (disch := decide) only [m71,m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs55,m71,m70,m69,m68,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock55 (e : Boundary c p s) : Advances c p s (.g55) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 71) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32) := h.values
  rcases _regs with ⟨rev,rsz,rv⟩
  let m71 := t
  have l71 : Live c p s m71 71 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 71 none, event c.base 72 none] u ∧ AtGate c p s x u (if c.a.q.event 32 ≥ 5#64 then .bad else .g56)
  split
  · rename_i hb
    have ex71 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 71 m71) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 5
      rfl (put5 _ _)
    let m72 := advanceRegister c.base 71 m71 .x5 (5#64)
    obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x5 (5#64) rfl (by decide) rfl ex71
    have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
    have p72_15 : m72.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m72,m71,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p72_5 : m72.regs.get? .x5 = some (5#64) := by
      simp (disch := decide) only [m72,m71,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run72 := (stepBranch (j:=278) (k:=73) e l72 824
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 32) (5#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p72_15)) (reg5 _ _ ((prepare_read (by decide)).trans p72_5))).1
    have test72 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 32) (5#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test72] at run72
    let m278 := redirect c.base 72 278 m72
    obtain ⟨h72,l278⟩ := l72.taken (j:=278) e run72
    have r72 : Recorded c (event c.base 72) m72 m278 := h72.recorded rfl
    refine ⟨m278, (r71 (r72 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m72,m71,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m72,m71,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex71 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 71 m71) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 5
      rfl (put5 _ _)
    let m72 := advanceRegister c.base 71 m71 .x5 (5#64)
    obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x5 (5#64) rfl (by decide) rfl ex71
    have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
    have p72_15 : m72.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m72,m71,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p72_5 : m72.regs.get? .x5 = some (5#64) := by
      simp (disch := decide) only [m72,m71,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run72 := (stepBranch (j:=278) (k:=73) e l72 824
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 32) (5#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p72_15)) (reg5 _ _ ((prepare_read (by decide)).trans p72_5))).1
    have test72 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 32) (5#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test72] at run72
    let m73 := proceed c.base 72 m72
    obtain ⟨h72,l73⟩ := l72.fall (j:=73) e rfl run72
    have r72 : Recorded c (event c.base 72) m72 m73 := h72.recorded rfl
    refine ⟨m73, (r71 (r72 (.done _))), h.fixed.update l73.stable ?_ l73.loaded rfl, l73.pc, ?_⟩
    · simp (disch := decide) only [m73,m72,m71,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs56,m73,m72,m71,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock56 (e : Boundary c p s) : Advances c p s (.g56) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 73) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32) := h.values
  rcases _regs with ⟨rev,rsz,rv⟩
  let m73 := t
  have l73 : Live c p s m73 73 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 73 none, event c.base 74 none] u ∧ AtGate c p s x u (.g59 40 (c.a.q.field 32))
  have p73_10 : m73.regs.get? .x10 = some (c.a.input) := by
    simp (disch := decide) only [m73,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack]
  have ex73 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 73 m73) _ (.Regidx 10) (.Regidx 17) .ADDI (c.a.input) 40
    (reg10 _ _ ((prepare_read (by decide)).trans p73_10)) (put17 _ _)
  let m74 := advanceRegister c.base 73 m73 .x17 ((c.a.input + 40#64))
  obtain ⟨h73,l74⟩ := l73.writeReg (j:=74) e .x17 ((c.a.input + 40#64)) rfl (by decide) rfl ex73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  have p74_13 : m74.regs.get? .x13 = some (c.a.q.event 0) := by
    simp (disch := decide) only [m74,advance_known,advance_other,store_other,redirected,proceeded,m73,rev,rsz,rv,h.fixed.stack]
  have ex74 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 74 m74) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4056
    (reg13 _ _ ((prepare_read (by decide)).trans p74_13)) (put16 _ _)
  have sub74 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4056 = a - 40#64 := by
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (a + ·) (show sign_extend (m := 64) (4056#12) = -40#64 from rfl)
  rw [sub74] at ex74
  let m75 := advanceRegister c.base 74 m74 .x16 ((c.a.q.event 0 - 40#64))
  obtain ⟨h74,l75⟩ := l74.writeReg (j:=75) e .x16 ((c.a.q.event 0 - 40#64)) rfl (by decide) rfl ex74
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  refine ⟨m75, (r73 (r74 (.done _))), h.fixed.update l75.stable ?_ l75.loaded rfl, l75.pc, ?_⟩
  · simp (disch := decide) only [m75,m74,m73,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack]
  simp (disch := decide) only [regs59,m75,m74,m73,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock59 (e : Boundary c p s) (off n : Nat) : Advances c p s (.g59 off n) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 75) := h.pc
  have _regs : t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off)) := h.values
  rcases _regs with ⟨rv,rroom,rcursor⟩
  let m75 := t
  have l75 : Live c p s m75 75 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 75 none, event c.base 76 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - word off) < 136#64 then .bad else .g60 off n)
  split
  · rename_i hb
    have ex75 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 75 m75) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 136
      rfl (put5 _ _)
    let m76 := advanceRegister c.base 75 m75 .x5 (136#64)
    obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x5 (136#64) rfl (by decide) rfl ex75
    have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
    have p76_16 : m76.regs.get? .x16 = some ((c.a.q.event 0 - word off)) := by
      simp (disch := decide) only [m76,m75,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p76_5 : m76.regs.get? .x5 = some (136#64) := by
      simp (disch := decide) only [m76,m75,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run76 := (stepBranch (j:=278) (k:=77) e l76 808
      (.Regidx 16) (.Regidx 5) .BLTU ((c.a.q.event 0 - word off)) (136#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p76_16)) (reg5 _ _ ((prepare_read (by decide)).trans p76_5))).1
    have test76 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - word off)) (136#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test76] at run76
    let m278 := redirect c.base 76 278 m76
    obtain ⟨h76,l278⟩ := l76.taken (j:=278) e run76
    have r76 : Recorded c (event c.base 76) m76 m278 := h76.recorded rfl
    refine ⟨m278, (r75 (r76 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex75 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 75 m75) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 136
      rfl (put5 _ _)
    let m76 := advanceRegister c.base 75 m75 .x5 (136#64)
    obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x5 (136#64) rfl (by decide) rfl ex75
    have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
    have p76_16 : m76.regs.get? .x16 = some ((c.a.q.event 0 - word off)) := by
      simp (disch := decide) only [m76,m75,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p76_5 : m76.regs.get? .x5 = some (136#64) := by
      simp (disch := decide) only [m76,m75,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run76 := (stepBranch (j:=278) (k:=77) e l76 808
      (.Regidx 16) (.Regidx 5) .BLTU ((c.a.q.event 0 - word off)) (136#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p76_16)) (reg5 _ _ ((prepare_read (by decide)).trans p76_5))).1
    have test76 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - word off)) (136#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test76] at run76
    let m77 := proceed c.base 76 m76
    obtain ⟨h76,l77⟩ := l76.fall (j:=77) e rfl run76
    have r76 : Recorded c (event c.base 76) m76 m77 := h76.recorded rfl
    refine ⟨m77, (r75 (r76 (.done _))), h.fixed.update l77.stable ?_ l77.loaded rfl, l77.pc, ?_⟩
    · simp (disch := decide) only [m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack]
    simp (disch := decide) only [regs60,m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock60 (e : Boundary c p s) (off n : Nat) : Advances c p s (.g60 off n) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 77) := h.pc
  have _regs : t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off)) := h.values
  rcases _regs with ⟨rv,rroom,rcursor⟩
  let m77 := t
  have l77 : Live c p s m77 77 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 77 (some (c.a.input + word off,8)), event c.base 78 none, event c.base 79 none] u ∧ AtGate c p s x u (if c.a.q.event off < 1#64 then .bad else .g62 off n)
  split
  · rename_i hb
    have p77_17 : m77.regs.get? .x17 = some ((c.a.input + word off)) := by
      simp (disch := decide) only [m77,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack]
    have ok77 : c.access ((c.a.input + word off)) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨off, _safe.1, _safe.2, rfl⟩))⟩)
    have value77 : loadWord p m77 ((c.a.input + word off)) = c.a.q.event off := by
      exact h.fixed.inputs.owns60_60 off n _seen _safe
    let m78 := advanceRegister c.base 77 m77 .x14 (c.a.q.event off)
    obtain ⟨h77,l78⟩ := l77.load (j:=78) (ptr:=(c.a.input + word off)) (a:=(c.a.input + word off)) (word:=c.a.q.event off) e
      (.Regidx 17) (.Regidx 14) 0 .x14 id rfl ok77 (e.readAligned _ _ ok77) (by change (c.a.input + word off) + 0#64 = _; simp)
      (reg17 _ _ ((prepare_read (by decide)).trans p77_17)) value77 put14 rfl (by decide) rfl
    have r77 : Recorded c (event c.base 77 (some ((c.a.input + word off),8))) m77 m78 := by
      apply h77.recorded
      change event c.base 77 ((m77.regs.get? .x17).map fun a => (a+0#64,8)) = _
      rw [p77_17]; simp
    have ex78 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 78 m78) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m79 := advanceRegister c.base 78 m78 .x5 (1#64)
    obtain ⟨h78,l79⟩ := l78.writeReg (j:=79) e .x5 (1#64) rfl (by decide) rfl ex78
    have r78 : Recorded c (event c.base 78) m78 m79 := h78.recorded rfl
    have p79_14 : m79.regs.get? .x14 = some (c.a.q.event off) := by
      simp (disch := decide) only [m79,m78,m77,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p79_5 : m79.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m79,m78,m77,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run79 := (stepBranch (j:=278) (k:=80) e l79 796
      (.Regidx 14) (.Regidx 5) .BLTU (c.a.q.event off) (1#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p79_14)) (reg5 _ _ ((prepare_read (by decide)).trans p79_5))).1
    have test79 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event off) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test79] at run79
    let m278 := redirect c.base 79 278 m79
    obtain ⟨h79,l278⟩ := l79.taken (j:=278) e run79
    have r79 : Recorded c (event c.base 79) m79 m278 := h79.recorded rfl
    refine ⟨m278, (r77 (r78 (r79 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m79,m78,m77,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m79,m78,m77,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p77_17 : m77.regs.get? .x17 = some ((c.a.input + word off)) := by
      simp (disch := decide) only [m77,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack]
    have ok77 : c.access ((c.a.input + word off)) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨off, _safe.1, _safe.2, rfl⟩))⟩)
    have value77 : loadWord p m77 ((c.a.input + word off)) = c.a.q.event off := by
      exact h.fixed.inputs.owns60_60 off n _seen _safe
    let m78 := advanceRegister c.base 77 m77 .x14 (c.a.q.event off)
    obtain ⟨h77,l78⟩ := l77.load (j:=78) (ptr:=(c.a.input + word off)) (a:=(c.a.input + word off)) (word:=c.a.q.event off) e
      (.Regidx 17) (.Regidx 14) 0 .x14 id rfl ok77 (e.readAligned _ _ ok77) (by change (c.a.input + word off) + 0#64 = _; simp)
      (reg17 _ _ ((prepare_read (by decide)).trans p77_17)) value77 put14 rfl (by decide) rfl
    have r77 : Recorded c (event c.base 77 (some ((c.a.input + word off),8))) m77 m78 := by
      apply h77.recorded
      change event c.base 77 ((m77.regs.get? .x17).map fun a => (a+0#64,8)) = _
      rw [p77_17]; simp
    have ex78 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 78 m78) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m79 := advanceRegister c.base 78 m78 .x5 (1#64)
    obtain ⟨h78,l79⟩ := l78.writeReg (j:=79) e .x5 (1#64) rfl (by decide) rfl ex78
    have r78 : Recorded c (event c.base 78) m78 m79 := h78.recorded rfl
    have p79_14 : m79.regs.get? .x14 = some (c.a.q.event off) := by
      simp (disch := decide) only [m79,m78,m77,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p79_5 : m79.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m79,m78,m77,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run79 := (stepBranch (j:=278) (k:=80) e l79 796
      (.Regidx 14) (.Regidx 5) .BLTU (c.a.q.event off) (1#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p79_14)) (reg5 _ _ ((prepare_read (by decide)).trans p79_5))).1
    have test79 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event off) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test79] at run79
    let m80 := proceed c.base 79 m79
    obtain ⟨h79,l80⟩ := l79.fall (j:=80) e rfl run79
    have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
    refine ⟨m80, (r77 (r78 (r79 (.done _)))), h.fixed.update l80.stable ?_ l80.loaded rfl, l80.pc, ?_⟩
    · simp (disch := decide) only [m80,m79,m78,m77,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack]
    simp (disch := decide) only [regs62,m80,m79,m78,m77,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock62 (e : Boundary c p s) (off n : Nat) : Advances c p s (.g62 off n) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 80) := h.pc
  have _regs : t.regs.get? .x14 = some (c.a.q.event off) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off)) := h.values
  rcases _regs with ⟨rlen,rv,rroom,rcursor⟩
  let m80 := t
  have l80 : Live c p s m80 80 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 80 none, event c.base 81 none] u ∧ AtGate c p s x u (if c.a.q.event off ≥ 129#64 then .bad else .g63 off n)
  split
  · rename_i hb
    have ex80 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 80 m80) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 129
      rfl (put5 _ _)
    let m81 := advanceRegister c.base 80 m80 .x5 (129#64)
    obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x5 (129#64) rfl (by decide) rfl ex80
    have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
    have p81_14 : m81.regs.get? .x14 = some (c.a.q.event off) := by
      simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p81_5 : m81.regs.get? .x5 = some (129#64) := by
      simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run81 := (stepBranch (j:=278) (k:=82) e l81 788
      (.Regidx 14) (.Regidx 5) .BGEU (c.a.q.event off) (129#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p81_14)) (reg5 _ _ ((prepare_read (by decide)).trans p81_5))).1
    have test81 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event off) (129#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test81] at run81
    let m278 := redirect c.base 81 278 m81
    obtain ⟨h81,l278⟩ := l81.taken (j:=278) e run81
    have r81 : Recorded c (event c.base 81) m81 m278 := h81.recorded rfl
    refine ⟨m278, (r80 (r81 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex80 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 80 m80) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 129
      rfl (put5 _ _)
    let m81 := advanceRegister c.base 80 m80 .x5 (129#64)
    obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x5 (129#64) rfl (by decide) rfl ex80
    have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
    have p81_14 : m81.regs.get? .x14 = some (c.a.q.event off) := by
      simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p81_5 : m81.regs.get? .x5 = some (129#64) := by
      simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run81 := (stepBranch (j:=278) (k:=82) e l81 788
      (.Regidx 14) (.Regidx 5) .BGEU (c.a.q.event off) (129#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p81_14)) (reg5 _ _ ((prepare_read (by decide)).trans p81_5))).1
    have test81 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event off) (129#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test81] at run81
    let m82 := proceed c.base 81 m81
    obtain ⟨h81,l82⟩ := l81.fall (j:=82) e rfl run81
    have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
    refine ⟨m82, (r80 (r81 (.done _))), h.fixed.update l82.stable ?_ l82.loaded rfl, l82.pc, ?_⟩
    · simp (disch := decide) only [m82,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack]
    simp (disch := decide) only [regs63,m82,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock63 (e : Boundary c p s) (off n : Nat) : Advances c p s (.g63 off n) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 82) := h.pc
  have _regs : t.regs.get? .x14 = some (c.a.q.event off) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off)) := h.values
  rcases _regs with ⟨rlen,rv,rroom,rcursor⟩
  let m82 := t
  have l82 : Live c p s m82 82 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 82 none] u ∧ AtGate c p s x u (.g65 off n (off+8) (c.a.q.field off))
  have p82_17 : m82.regs.get? .x17 = some ((c.a.input + word off)) := by
    simp (disch := decide) only [m82,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack]
  have ex82 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 82 m82) _ (.Regidx 17) (.Regidx 11) .ADDI ((c.a.input + word off)) 8
    (reg17 _ _ ((prepare_read (by decide)).trans p82_17)) (put11 _ _)
  let m83 := advanceRegister c.base 82 m82 .x11 (((c.a.input + word off) + 8#64))
  obtain ⟨h82,l83⟩ := l82.writeReg (j:=83) e .x11 (((c.a.input + word off) + 8#64)) rfl (by decide) rfl ex82
  have r82 : Recorded c (event c.base 82) m82 m83 := h82.recorded rfl
  refine ⟨m83, (r82 (.done _)), h.fixed.update l83.stable ?_ l83.loaded rfl, l83.pc, ?_⟩
  · simp (disch := decide) only [m83,m82,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack]
  simp (disch := decide) only [regs65,m83,m82,advance_known,advance_other,store_other,redirected,proceeded,rlen,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock65 (e : Boundary c p s) (off n pos len : Nat) : Advances c p s (.g65 off n pos len) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 83) := h.pc
  have _regs : t.regs.get? .x11 = some ((c.a.input + word pos)) ∧ t.regs.get? .x14 = some (word len) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off)) := h.values
  rcases _regs with ⟨rchar,rlen,rv,rroom,rcursor⟩
  let m83 := t
  have l83 : Live c p s m83 83 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 83 (some (c.a.input + word pos,1)), event c.base 84 none, event c.base 85 none] u ∧ AtGate c p s x u (if (c.a.q.octet pos).setWidth 64 = 10#64 then .bad else .g67 off n pos len)
  split
  · rename_i hb
    have p83_11 : m83.regs.get? .x11 = some ((c.a.input + word pos)) := by
      simp (disch := decide) only [m83,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have b83 : (p.view t).byteAt ((c.a.input + word pos)) = c.a.q.octet pos := by
      exact h.fixed.inputs.owns65_65 off n pos len _seen _safe
    let m84 := advanceRegister c.base 83 m83 .x12 ((c.a.q.octet pos).setWidth 64)
    obtain ⟨h83,l84⟩ := l83.loadByte (j:=84) (ptr:=(c.a.input + word pos)) (a:=(c.a.input + word pos)) (x:=c.a.q.octet pos) e 0 rfl
      (.inr ⟨rfl,⟨pos,_safe,rfl⟩⟩) (by change _ + 0#64 = _; simp) p83_11 b83 rfl
    have r83 : Recorded c (event c.base 83 (some ((c.a.input + word pos),1))) m83 m84 := by
      apply h83.recorded
      change event c.base 83 ((m83.regs.get? .x11).map fun a => (a+0#64,1)) = _
      rw [p83_11];simp
    have ex84 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 84 m84) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 10
      rfl (put5 _ _)
    let m85 := advanceRegister c.base 84 m84 .x5 (10#64)
    obtain ⟨h84,l85⟩ := l84.writeReg (j:=85) e .x5 (10#64) rfl (by decide) rfl ex84
    have r84 : Recorded c (event c.base 84) m84 m85 := h84.recorded rfl
    have p85_12 : m85.regs.get? .x12 = some ((c.a.q.octet pos).setWidth 64) := by
      simp (disch := decide) only [m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p85_5 : m85.regs.get? .x5 = some (10#64) := by
      simp (disch := decide) only [m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run85 := (stepBranch (j:=278) (k:=86) e l85 772
      (.Regidx 12) (.Regidx 5) .BEQ ((c.a.q.octet pos).setWidth 64) (10#64) rfl rfl rfl (reg12 _ _ ((prepare_read (by decide)).trans p85_12)) (reg5 _ _ ((prepare_read (by decide)).trans p85_5))).1
    have test85 : BehaviourPenalty.RISCV64.branchTaken .BEQ ((c.a.q.octet pos).setWidth 64) (10#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test85] at run85
    let m278 := redirect c.base 85 278 m85
    obtain ⟨h85,l278⟩ := l85.taken (j:=278) e run85
    have r85 : Recorded c (event c.base 85) m85 m278 := h85.recorded rfl
    refine ⟨m278, (r83 (r84 (r85 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p83_11 : m83.regs.get? .x11 = some ((c.a.input + word pos)) := by
      simp (disch := decide) only [m83,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have b83 : (p.view t).byteAt ((c.a.input + word pos)) = c.a.q.octet pos := by
      exact h.fixed.inputs.owns65_65 off n pos len _seen _safe
    let m84 := advanceRegister c.base 83 m83 .x12 ((c.a.q.octet pos).setWidth 64)
    obtain ⟨h83,l84⟩ := l83.loadByte (j:=84) (ptr:=(c.a.input + word pos)) (a:=(c.a.input + word pos)) (x:=c.a.q.octet pos) e 0 rfl
      (.inr ⟨rfl,⟨pos,_safe,rfl⟩⟩) (by change _ + 0#64 = _; simp) p83_11 b83 rfl
    have r83 : Recorded c (event c.base 83 (some ((c.a.input + word pos),1))) m83 m84 := by
      apply h83.recorded
      change event c.base 83 ((m83.regs.get? .x11).map fun a => (a+0#64,1)) = _
      rw [p83_11];simp
    have ex84 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 84 m84) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 10
      rfl (put5 _ _)
    let m85 := advanceRegister c.base 84 m84 .x5 (10#64)
    obtain ⟨h84,l85⟩ := l84.writeReg (j:=85) e .x5 (10#64) rfl (by decide) rfl ex84
    have r84 : Recorded c (event c.base 84) m84 m85 := h84.recorded rfl
    have p85_12 : m85.regs.get? .x12 = some ((c.a.q.octet pos).setWidth 64) := by
      simp (disch := decide) only [m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p85_5 : m85.regs.get? .x5 = some (10#64) := by
      simp (disch := decide) only [m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run85 := (stepBranch (j:=278) (k:=86) e l85 772
      (.Regidx 12) (.Regidx 5) .BEQ ((c.a.q.octet pos).setWidth 64) (10#64) rfl rfl rfl (reg12 _ _ ((prepare_read (by decide)).trans p85_12)) (reg5 _ _ ((prepare_read (by decide)).trans p85_5))).1
    have test85 : BehaviourPenalty.RISCV64.branchTaken .BEQ ((c.a.q.octet pos).setWidth 64) (10#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test85] at run85
    let m86 := proceed c.base 85 m85
    obtain ⟨h85,l86⟩ := l85.fall (j:=86) e rfl run85
    have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
    refine ⟨m86, (r83 (r84 (r85 (.done _)))), h.fixed.update l86.stable ?_ l86.loaded rfl, l86.pc, ?_⟩
    · simp (disch := decide) only [m86,m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack]
    simp (disch := decide) only [regs67,m86,m85,m84,m83,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock74 (e : Boundary c p s) : Advances c p s (.g74) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 93) := h.pc
  have _regs : True := h.values
  let m93 := t
  have l93 : Live c p s m93 93 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 93 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 93 280 m93
  obtain ⟨h93,l280⟩ := stepJump (j:=280) e l93 748 rfl rfl
  have r93 : Recorded c (event c.base 93) m93 m280 := h93.recorded rfl
  refine ⟨m280, (r93 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m93,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m93,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
