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

theorem advanceBlock180 (e : Boundary c p s) : Advances c p s (.g180) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 227) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.event 24) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - 56#64)) := h.values
  rcases _regs with ⟨rev,rstate,rv,rroom⟩
  let m227 := t
  have l227 : Live c p s m227 227 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 227 (some (c.a.state + word 688,8)), event c.base 228 none, event c.base 229 none, event c.base 230 (some (c.a.input + word 32,8)), event c.base 231 none] u ∧ AtGate c p s x u (if c.a.q.state 688 < c.a.q.event 32 then .bad else .g185)
  split
  · rename_i hb
    have p227_12 : m227.regs.get? .x12 = some (c.a.state) := by
      simp (disch := decide) only [m227,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack]
    have ok227 : c.access (c.a.state+688) 8 := (.inl ⟨rfl, .inr (.inr (.inr ⟨688, by decide, by decide, rfl⟩))⟩)
    have value227 : loadWord p m227 (c.a.state+688) = c.a.q.state 688 := by
      exact h.fixed.inputs.owns180_180  _seen _safe
    let m228 := advanceRegister c.base 227 m227 .x17 (c.a.q.state 688)
    obtain ⟨h227,l228⟩ := l227.load (j:=228) (ptr:=c.a.state) (a:=c.a.state+688) (word:=c.a.q.state 688) e
      (.Regidx 12) (.Regidx 17) 688 .x17 id rfl ok227 (e.readAligned _ _ ok227) rfl
      (reg12 _ _ ((prepare_read (by decide)).trans p227_12)) value227 put17 rfl (by decide) rfl
    have r227 : Recorded c (event c.base 227 (some (c.a.state+688,8))) m227 m228 := by
      apply h227.recorded
      change event c.base 227 ((m227.regs.get? .x12).map fun a => (a+688#64,8)) = _
      rw [p227_12]; rfl
    have p228_16 : m228.regs.get? .x16 = some ((c.a.q.event 0 - 56#64)) := by
      simp (disch := decide) only [m228,advance_known,advance_other,store_other,redirected,proceeded,m227,rev,rstate,rv,rroom,h.fixed.stack]
    have p228_15 : m228.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m228,advance_known,advance_other,store_other,redirected,proceeded,m227,rev,rstate,rv,rroom,h.fixed.stack]
    have ex228 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 228 m228) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB ((c.a.q.event 0 - 56#64)) (c.a.q.event 24)
      (reg16 _ _ ((prepare_read (by decide)).trans p228_16)) (reg15 _ _ ((prepare_read (by decide)).trans p228_15)) (put16 _ _)
    let m229 := advanceRegister c.base 228 m228 .x16 (((c.a.q.event 0 - 56#64) - c.a.q.event 24))
    obtain ⟨h228,l229⟩ := l228.writeReg (j:=229) e .x16 (((c.a.q.event 0 - 56#64) - c.a.q.event 24)) rfl (by decide) rfl ex228
    have r228 : Recorded c (event c.base 228) m228 m229 := h228.recorded rfl
    have p229_16 : m229.regs.get? .x16 = some (((c.a.q.event 0 - 56#64) - c.a.q.event 24)) := by
      simp (disch := decide) only [m229,advance_known,advance_other,store_other,redirected,proceeded,m228,m227,rev,rstate,rv,rroom,h.fixed.stack]
    have ex229 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 229 m229) _ (.Regidx 16) (.Regidx 16) .ANDI (((c.a.q.event 0 - 56#64) - c.a.q.event 24)) 4088
      (reg16 _ _ ((prepare_read (by decide)).trans p229_16)) (put16 _ _)
    let m230 := advanceRegister c.base 229 m229 .x16 ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64))
    obtain ⟨h229,l230⟩ := l229.writeReg (j:=230) e .x16 ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) rfl (by decide) rfl ex229
    have r229 : Recorded c (event c.base 229) m229 m230 := h229.recorded rfl
    have p230_10 : m230.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m230,advance_known,advance_other,store_other,redirected,proceeded,m229,m228,m227,rev,rstate,rv,rroom,h.fixed.stack]
    have ok230 : c.access (c.a.input+32) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨32, _safe, by decide, rfl⟩))⟩)
    have value230 : loadWord p m230 (c.a.input+32) = c.a.q.event 32 := by
      exact h.fixed.inputs.owns180_183  _seen _safe
    let m231 := advanceRegister c.base 230 m230 .x15 (c.a.q.event 32)
    obtain ⟨h230,l231⟩ := l230.load (j:=231) (ptr:=c.a.input) (a:=c.a.input+32) (word:=c.a.q.event 32) e
      (.Regidx 10) (.Regidx 15) 32 .x15 id rfl ok230 (e.readAligned _ _ ok230) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p230_10)) value230 put15 rfl (by decide) rfl
    have r230 : Recorded c (event c.base 230 (some (c.a.input+32,8))) m230 m231 := by
      apply h230.recorded
      change event c.base 230 ((m230.regs.get? .x10).map fun a => (a+32#64,8)) = _
      rw [p230_10]; rfl
    have p231_17 : m231.regs.get? .x17 = some (c.a.q.state 688) := by
      simp (disch := decide) only [m231,m230,m229,m228,m227,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p231_15 : m231.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m231,m230,m229,m228,m227,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run231 := (stepBranch (j:=278) (k:=232) e l231 188
      (.Regidx 17) (.Regidx 15) .BLTU (c.a.q.state 688) (c.a.q.event 32) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p231_17)) (reg15 _ _ ((prepare_read (by decide)).trans p231_15))).1
    have test231 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.state 688) (c.a.q.event 32) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test231] at run231
    let m278 := redirect c.base 231 278 m231
    obtain ⟨h231,l278⟩ := l231.taken (j:=278) e run231
    have r231 : Recorded c (event c.base 231) m231 m278 := h231.recorded rfl
    refine ⟨m278, (r227 (r228 (r229 (r230 (r231 (.done _)))))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m231,m230,m229,m228,m227,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m231,m230,m229,m228,m227,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p227_12 : m227.regs.get? .x12 = some (c.a.state) := by
      simp (disch := decide) only [m227,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack]
    have ok227 : c.access (c.a.state+688) 8 := (.inl ⟨rfl, .inr (.inr (.inr ⟨688, by decide, by decide, rfl⟩))⟩)
    have value227 : loadWord p m227 (c.a.state+688) = c.a.q.state 688 := by
      exact h.fixed.inputs.owns180_180  _seen _safe
    let m228 := advanceRegister c.base 227 m227 .x17 (c.a.q.state 688)
    obtain ⟨h227,l228⟩ := l227.load (j:=228) (ptr:=c.a.state) (a:=c.a.state+688) (word:=c.a.q.state 688) e
      (.Regidx 12) (.Regidx 17) 688 .x17 id rfl ok227 (e.readAligned _ _ ok227) rfl
      (reg12 _ _ ((prepare_read (by decide)).trans p227_12)) value227 put17 rfl (by decide) rfl
    have r227 : Recorded c (event c.base 227 (some (c.a.state+688,8))) m227 m228 := by
      apply h227.recorded
      change event c.base 227 ((m227.regs.get? .x12).map fun a => (a+688#64,8)) = _
      rw [p227_12]; rfl
    have p228_16 : m228.regs.get? .x16 = some ((c.a.q.event 0 - 56#64)) := by
      simp (disch := decide) only [m228,advance_known,advance_other,store_other,redirected,proceeded,m227,rev,rstate,rv,rroom,h.fixed.stack]
    have p228_15 : m228.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m228,advance_known,advance_other,store_other,redirected,proceeded,m227,rev,rstate,rv,rroom,h.fixed.stack]
    have ex228 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 228 m228) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB ((c.a.q.event 0 - 56#64)) (c.a.q.event 24)
      (reg16 _ _ ((prepare_read (by decide)).trans p228_16)) (reg15 _ _ ((prepare_read (by decide)).trans p228_15)) (put16 _ _)
    let m229 := advanceRegister c.base 228 m228 .x16 (((c.a.q.event 0 - 56#64) - c.a.q.event 24))
    obtain ⟨h228,l229⟩ := l228.writeReg (j:=229) e .x16 (((c.a.q.event 0 - 56#64) - c.a.q.event 24)) rfl (by decide) rfl ex228
    have r228 : Recorded c (event c.base 228) m228 m229 := h228.recorded rfl
    have p229_16 : m229.regs.get? .x16 = some (((c.a.q.event 0 - 56#64) - c.a.q.event 24)) := by
      simp (disch := decide) only [m229,advance_known,advance_other,store_other,redirected,proceeded,m228,m227,rev,rstate,rv,rroom,h.fixed.stack]
    have ex229 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 229 m229) _ (.Regidx 16) (.Regidx 16) .ANDI (((c.a.q.event 0 - 56#64) - c.a.q.event 24)) 4088
      (reg16 _ _ ((prepare_read (by decide)).trans p229_16)) (put16 _ _)
    let m230 := advanceRegister c.base 229 m229 .x16 ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64))
    obtain ⟨h229,l230⟩ := l229.writeReg (j:=230) e .x16 ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) rfl (by decide) rfl ex229
    have r229 : Recorded c (event c.base 229) m229 m230 := h229.recorded rfl
    have p230_10 : m230.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m230,advance_known,advance_other,store_other,redirected,proceeded,m229,m228,m227,rev,rstate,rv,rroom,h.fixed.stack]
    have ok230 : c.access (c.a.input+32) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨32, _safe, by decide, rfl⟩))⟩)
    have value230 : loadWord p m230 (c.a.input+32) = c.a.q.event 32 := by
      exact h.fixed.inputs.owns180_183  _seen _safe
    let m231 := advanceRegister c.base 230 m230 .x15 (c.a.q.event 32)
    obtain ⟨h230,l231⟩ := l230.load (j:=231) (ptr:=c.a.input) (a:=c.a.input+32) (word:=c.a.q.event 32) e
      (.Regidx 10) (.Regidx 15) 32 .x15 id rfl ok230 (e.readAligned _ _ ok230) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p230_10)) value230 put15 rfl (by decide) rfl
    have r230 : Recorded c (event c.base 230 (some (c.a.input+32,8))) m230 m231 := by
      apply h230.recorded
      change event c.base 230 ((m230.regs.get? .x10).map fun a => (a+32#64,8)) = _
      rw [p230_10]; rfl
    have p231_17 : m231.regs.get? .x17 = some (c.a.q.state 688) := by
      simp (disch := decide) only [m231,m230,m229,m228,m227,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p231_15 : m231.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m231,m230,m229,m228,m227,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run231 := (stepBranch (j:=278) (k:=232) e l231 188
      (.Regidx 17) (.Regidx 15) .BLTU (c.a.q.state 688) (c.a.q.event 32) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p231_17)) (reg15 _ _ ((prepare_read (by decide)).trans p231_15))).1
    have test231 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.state 688) (c.a.q.event 32) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test231] at run231
    let m232 := proceed c.base 231 m231
    obtain ⟨h231,l232⟩ := l231.fall (j:=232) e rfl run231
    have r231 : Recorded c (event c.base 231) m231 m232 := h231.recorded rfl
    refine ⟨m232, (r227 (r228 (r229 (r230 (r231 (.done _)))))), h.fixed.update l232.stable ?_ l232.loaded rfl, l232.pc, ?_⟩
    · simp (disch := decide) only [m232,m231,m230,m229,m228,m227,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack]
    simp (disch := decide) only [regs185,m232,m231,m230,m229,m228,m227,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,rroom,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock185 (e : Boundary c p s) : Advances c p s (.g185) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 232) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 32) ∧ t.regs.get? .x16 = some ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688) := h.values
  rcases _regs with ⟨rev,rv,rroom,rlimit⟩
  let m232 := t
  have l232 : Live c p s m232 232 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 232 none] u ∧ AtGate c p s x u (if (((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) < c.a.q.event 32 then .bad else .g186)
  split
  · rename_i hb
    have p232_16 : m232.regs.get? .x16 = some ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m232,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p232_15 : m232.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m232,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run232 := (stepBranch (j:=278) (k:=233) e l232 184
      (.Regidx 16) (.Regidx 15) .BLTU ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) (c.a.q.event 32) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p232_16)) (reg15 _ _ ((prepare_read (by decide)).trans p232_15))).1
    have test232 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) (c.a.q.event 32) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test232] at run232
    let m278 := redirect c.base 232 278 m232
    obtain ⟨h232,l278⟩ := l232.taken (j:=278) e run232
    have r232 : Recorded c (event c.base 232) m232 m278 := h232.recorded rfl
    refine ⟨m278, (r232 (.done _)), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m232,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m232,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p232_16 : m232.regs.get? .x16 = some ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m232,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p232_15 : m232.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m232,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run232 := (stepBranch (j:=278) (k:=233) e l232 184
      (.Regidx 16) (.Regidx 15) .BLTU ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) (c.a.q.event 32) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p232_16)) (reg15 _ _ ((prepare_read (by decide)).trans p232_15))).1
    have test232 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) (c.a.q.event 32) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test232] at run232
    let m233 := proceed c.base 232 m232
    obtain ⟨h232,l233⟩ := l232.fall (j:=233) e rfl run232
    have r232 : Recorded c (event c.base 232) m232 m233 := h232.recorded rfl
    refine ⟨m233, (r232 (.done _)), h.fixed.update l233.stable ?_ l233.loaded rfl, l233.pc, ?_⟩
    · simp (disch := decide) only [m233,m232,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    simp (disch := decide) only [regs186,m233,m232,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock186 (e : Boundary c p s) : Advances c p s (.g186) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 233) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 32) ∧ t.regs.get? .x16 = some ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688) := h.values
  rcases _regs with ⟨rev,rv,rroom,rlimit⟩
  let m233 := t
  have l233 : Live c p s m233 233 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 233 none, event c.base 234 none, event c.base 235 (some (c.a.input + word 40,8)), event c.base 236 none] u ∧ AtGate c p s x u (if c.a.q.state 688 < c.a.q.event 40 then .bad else .g190)
  split
  · rename_i hb
    have p233_16 : m233.regs.get? .x16 = some ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    have p233_15 : m233.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    have ex233 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 233 m233) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) (c.a.q.event 32)
      (reg16 _ _ ((prepare_read (by decide)).trans p233_16)) (reg15 _ _ ((prepare_read (by decide)).trans p233_15)) (put16 _ _)
    let m234 := advanceRegister c.base 233 m233 .x16 (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32))
    obtain ⟨h233,l234⟩ := l233.writeReg (j:=234) e .x16 (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32)) rfl (by decide) rfl ex233
    have r233 : Recorded c (event c.base 233) m233 m234 := h233.recorded rfl
    have p234_16 : m234.regs.get? .x16 = some (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32)) := by
      simp (disch := decide) only [m234,advance_known,advance_other,store_other,redirected,proceeded,m233,rev,rv,rroom,rlimit,h.fixed.stack]
    have ex234 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 234 m234) _ (.Regidx 16) (.Regidx 16) .ANDI (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32)) 4088
      (reg16 _ _ ((prepare_read (by decide)).trans p234_16)) (put16 _ _)
    let m235 := advanceRegister c.base 234 m234 .x16 ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64))
    obtain ⟨h234,l235⟩ := l234.writeReg (j:=235) e .x16 ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) rfl (by decide) rfl ex234
    have r234 : Recorded c (event c.base 234) m234 m235 := h234.recorded rfl
    have p235_10 : m235.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m235,advance_known,advance_other,store_other,redirected,proceeded,m234,m233,rev,rv,rroom,rlimit,h.fixed.stack]
    have ok235 : c.access (c.a.input+40) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨40, _safe, by decide, rfl⟩))⟩)
    have value235 : loadWord p m235 (c.a.input+40) = c.a.q.event 40 := by
      exact h.fixed.inputs.owns186_188  _seen _safe
    let m236 := advanceRegister c.base 235 m235 .x15 (c.a.q.event 40)
    obtain ⟨h235,l236⟩ := l235.load (j:=236) (ptr:=c.a.input) (a:=c.a.input+40) (word:=c.a.q.event 40) e
      (.Regidx 10) (.Regidx 15) 40 .x15 id rfl ok235 (e.readAligned _ _ ok235) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p235_10)) value235 put15 rfl (by decide) rfl
    have r235 : Recorded c (event c.base 235 (some (c.a.input+40,8))) m235 m236 := by
      apply h235.recorded
      change event c.base 235 ((m235.regs.get? .x10).map fun a => (a+40#64,8)) = _
      rw [p235_10]; rfl
    have p236_17 : m236.regs.get? .x17 = some (c.a.q.state 688) := by
      simp (disch := decide) only [m236,m235,m234,m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p236_15 : m236.regs.get? .x15 = some (c.a.q.event 40) := by
      simp (disch := decide) only [m236,m235,m234,m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run236 := (stepBranch (j:=278) (k:=237) e l236 168
      (.Regidx 17) (.Regidx 15) .BLTU (c.a.q.state 688) (c.a.q.event 40) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p236_17)) (reg15 _ _ ((prepare_read (by decide)).trans p236_15))).1
    have test236 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.state 688) (c.a.q.event 40) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test236] at run236
    let m278 := redirect c.base 236 278 m236
    obtain ⟨h236,l278⟩ := l236.taken (j:=278) e run236
    have r236 : Recorded c (event c.base 236) m236 m278 := h236.recorded rfl
    refine ⟨m278, (r233 (r234 (r235 (r236 (.done _))))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m236,m235,m234,m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m236,m235,m234,m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p233_16 : m233.regs.get? .x16 = some ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    have p233_15 : m233.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    have ex233 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 233 m233) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64)) (c.a.q.event 32)
      (reg16 _ _ ((prepare_read (by decide)).trans p233_16)) (reg15 _ _ ((prepare_read (by decide)).trans p233_15)) (put16 _ _)
    let m234 := advanceRegister c.base 233 m233 .x16 (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32))
    obtain ⟨h233,l234⟩ := l233.writeReg (j:=234) e .x16 (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32)) rfl (by decide) rfl ex233
    have r233 : Recorded c (event c.base 233) m233 m234 := h233.recorded rfl
    have p234_16 : m234.regs.get? .x16 = some (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32)) := by
      simp (disch := decide) only [m234,advance_known,advance_other,store_other,redirected,proceeded,m233,rev,rv,rroom,rlimit,h.fixed.stack]
    have ex234 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 234 m234) _ (.Regidx 16) (.Regidx 16) .ANDI (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32)) 4088
      (reg16 _ _ ((prepare_read (by decide)).trans p234_16)) (put16 _ _)
    let m235 := advanceRegister c.base 234 m234 .x16 ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64))
    obtain ⟨h234,l235⟩ := l234.writeReg (j:=235) e .x16 ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) rfl (by decide) rfl ex234
    have r234 : Recorded c (event c.base 234) m234 m235 := h234.recorded rfl
    have p235_10 : m235.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m235,advance_known,advance_other,store_other,redirected,proceeded,m234,m233,rev,rv,rroom,rlimit,h.fixed.stack]
    have ok235 : c.access (c.a.input+40) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨40, _safe, by decide, rfl⟩))⟩)
    have value235 : loadWord p m235 (c.a.input+40) = c.a.q.event 40 := by
      exact h.fixed.inputs.owns186_188  _seen _safe
    let m236 := advanceRegister c.base 235 m235 .x15 (c.a.q.event 40)
    obtain ⟨h235,l236⟩ := l235.load (j:=236) (ptr:=c.a.input) (a:=c.a.input+40) (word:=c.a.q.event 40) e
      (.Regidx 10) (.Regidx 15) 40 .x15 id rfl ok235 (e.readAligned _ _ ok235) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p235_10)) value235 put15 rfl (by decide) rfl
    have r235 : Recorded c (event c.base 235 (some (c.a.input+40,8))) m235 m236 := by
      apply h235.recorded
      change event c.base 235 ((m235.regs.get? .x10).map fun a => (a+40#64,8)) = _
      rw [p235_10]; rfl
    have p236_17 : m236.regs.get? .x17 = some (c.a.q.state 688) := by
      simp (disch := decide) only [m236,m235,m234,m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p236_15 : m236.regs.get? .x15 = some (c.a.q.event 40) := by
      simp (disch := decide) only [m236,m235,m234,m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run236 := (stepBranch (j:=278) (k:=237) e l236 168
      (.Regidx 17) (.Regidx 15) .BLTU (c.a.q.state 688) (c.a.q.event 40) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p236_17)) (reg15 _ _ ((prepare_read (by decide)).trans p236_15))).1
    have test236 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.state 688) (c.a.q.event 40) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test236] at run236
    let m237 := proceed c.base 236 m236
    obtain ⟨h236,l237⟩ := l236.fall (j:=237) e rfl run236
    have r236 : Recorded c (event c.base 236) m236 m237 := h236.recorded rfl
    refine ⟨m237, (r233 (r234 (r235 (r236 (.done _))))), h.fixed.update l237.stable ?_ l237.loaded rfl, l237.pc, ?_⟩
    · simp (disch := decide) only [m237,m236,m235,m234,m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    simp (disch := decide) only [regs190,m237,m236,m235,m234,m233,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock190 (e : Boundary c p s) : Advances c p s (.g190) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 237) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 40) ∧ t.regs.get? .x16 = some ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688) := h.values
  rcases _regs with ⟨rev,rv,rroom,rlimit⟩
  let m237 := t
  have l237 : Live c p s m237 237 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 237 none] u ∧ AtGate c p s x u (if (((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) < c.a.q.event 40 then .bad else .g191)
  split
  · rename_i hb
    have p237_16 : m237.regs.get? .x16 = some ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m237,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p237_15 : m237.regs.get? .x15 = some (c.a.q.event 40) := by
      simp (disch := decide) only [m237,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run237 := (stepBranch (j:=278) (k:=238) e l237 164
      (.Regidx 16) (.Regidx 15) .BLTU ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) (c.a.q.event 40) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p237_16)) (reg15 _ _ ((prepare_read (by decide)).trans p237_15))).1
    have test237 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) (c.a.q.event 40) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test237] at run237
    let m278 := redirect c.base 237 278 m237
    obtain ⟨h237,l278⟩ := l237.taken (j:=278) e run237
    have r237 : Recorded c (event c.base 237) m237 m278 := h237.recorded rfl
    refine ⟨m278, (r237 (.done _)), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m237,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m237,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p237_16 : m237.regs.get? .x16 = some ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m237,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p237_15 : m237.regs.get? .x15 = some (c.a.q.event 40) := by
      simp (disch := decide) only [m237,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run237 := (stepBranch (j:=278) (k:=238) e l237 164
      (.Regidx 16) (.Regidx 15) .BLTU ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) (c.a.q.event 40) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p237_16)) (reg15 _ _ ((prepare_read (by decide)).trans p237_15))).1
    have test237 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) (c.a.q.event 40) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test237] at run237
    let m238 := proceed c.base 237 m237
    obtain ⟨h237,l238⟩ := l237.fall (j:=238) e rfl run237
    have r237 : Recorded c (event c.base 237) m237 m238 := h237.recorded rfl
    refine ⟨m238, (r237 (.done _)), h.fixed.update l238.stable ?_ l238.loaded rfl, l238.pc, ?_⟩
    · simp (disch := decide) only [m238,m237,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    simp (disch := decide) only [regs191,m238,m237,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock191 (e : Boundary c p s) : Advances c p s (.g191) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 238) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 40) ∧ t.regs.get? .x16 = some ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688) := h.values
  rcases _regs with ⟨rev,rv,rroom,rlimit⟩
  let m238 := t
  have l238 : Live c p s m238 238 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 238 none, event c.base 239 none, event c.base 240 (some (c.a.input + word 48,8)), event c.base 241 none] u ∧ AtGate c p s x u (if c.a.q.state 688 < c.a.q.event 48 then .bad else .g195)
  split
  · rename_i hb
    have p238_16 : m238.regs.get? .x16 = some ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    have p238_15 : m238.regs.get? .x15 = some (c.a.q.event 40) := by
      simp (disch := decide) only [m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    have ex238 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 238 m238) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) (c.a.q.event 40)
      (reg16 _ _ ((prepare_read (by decide)).trans p238_16)) (reg15 _ _ ((prepare_read (by decide)).trans p238_15)) (put16 _ _)
    let m239 := advanceRegister c.base 238 m238 .x16 (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40))
    obtain ⟨h238,l239⟩ := l238.writeReg (j:=239) e .x16 (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40)) rfl (by decide) rfl ex238
    have r238 : Recorded c (event c.base 238) m238 m239 := h238.recorded rfl
    have p239_16 : m239.regs.get? .x16 = some (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40)) := by
      simp (disch := decide) only [m239,advance_known,advance_other,store_other,redirected,proceeded,m238,rev,rv,rroom,rlimit,h.fixed.stack]
    have ex239 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 239 m239) _ (.Regidx 16) (.Regidx 16) .ANDI (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40)) 4088
      (reg16 _ _ ((prepare_read (by decide)).trans p239_16)) (put16 _ _)
    let m240 := advanceRegister c.base 239 m239 .x16 ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64))
    obtain ⟨h239,l240⟩ := l239.writeReg (j:=240) e .x16 ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64)) rfl (by decide) rfl ex239
    have r239 : Recorded c (event c.base 239) m239 m240 := h239.recorded rfl
    have p240_10 : m240.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m240,advance_known,advance_other,store_other,redirected,proceeded,m239,m238,rev,rv,rroom,rlimit,h.fixed.stack]
    have ok240 : c.access (c.a.input+48) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨48, _safe, by decide, rfl⟩))⟩)
    have value240 : loadWord p m240 (c.a.input+48) = c.a.q.event 48 := by
      exact h.fixed.inputs.owns191_193  _seen _safe
    let m241 := advanceRegister c.base 240 m240 .x15 (c.a.q.event 48)
    obtain ⟨h240,l241⟩ := l240.load (j:=241) (ptr:=c.a.input) (a:=c.a.input+48) (word:=c.a.q.event 48) e
      (.Regidx 10) (.Regidx 15) 48 .x15 id rfl ok240 (e.readAligned _ _ ok240) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p240_10)) value240 put15 rfl (by decide) rfl
    have r240 : Recorded c (event c.base 240 (some (c.a.input+48,8))) m240 m241 := by
      apply h240.recorded
      change event c.base 240 ((m240.regs.get? .x10).map fun a => (a+48#64,8)) = _
      rw [p240_10]; rfl
    have p241_17 : m241.regs.get? .x17 = some (c.a.q.state 688) := by
      simp (disch := decide) only [m241,m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p241_15 : m241.regs.get? .x15 = some (c.a.q.event 48) := by
      simp (disch := decide) only [m241,m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run241 := (stepBranch (j:=278) (k:=242) e l241 148
      (.Regidx 17) (.Regidx 15) .BLTU (c.a.q.state 688) (c.a.q.event 48) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p241_17)) (reg15 _ _ ((prepare_read (by decide)).trans p241_15))).1
    have test241 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.state 688) (c.a.q.event 48) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test241] at run241
    let m278 := redirect c.base 241 278 m241
    obtain ⟨h241,l278⟩ := l241.taken (j:=278) e run241
    have r241 : Recorded c (event c.base 241) m241 m278 := h241.recorded rfl
    refine ⟨m278, (r238 (r239 (r240 (r241 (.done _))))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m241,m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m241,m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p238_16 : m238.regs.get? .x16 = some ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    have p238_15 : m238.regs.get? .x15 = some (c.a.q.event 40) := by
      simp (disch := decide) only [m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    have ex238 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 238 m238) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64)) (c.a.q.event 40)
      (reg16 _ _ ((prepare_read (by decide)).trans p238_16)) (reg15 _ _ ((prepare_read (by decide)).trans p238_15)) (put16 _ _)
    let m239 := advanceRegister c.base 238 m238 .x16 (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40))
    obtain ⟨h238,l239⟩ := l238.writeReg (j:=239) e .x16 (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40)) rfl (by decide) rfl ex238
    have r238 : Recorded c (event c.base 238) m238 m239 := h238.recorded rfl
    have p239_16 : m239.regs.get? .x16 = some (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40)) := by
      simp (disch := decide) only [m239,advance_known,advance_other,store_other,redirected,proceeded,m238,rev,rv,rroom,rlimit,h.fixed.stack]
    have ex239 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 239 m239) _ (.Regidx 16) (.Regidx 16) .ANDI (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40)) 4088
      (reg16 _ _ ((prepare_read (by decide)).trans p239_16)) (put16 _ _)
    let m240 := advanceRegister c.base 239 m239 .x16 ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64))
    obtain ⟨h239,l240⟩ := l239.writeReg (j:=240) e .x16 ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64)) rfl (by decide) rfl ex239
    have r239 : Recorded c (event c.base 239) m239 m240 := h239.recorded rfl
    have p240_10 : m240.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m240,advance_known,advance_other,store_other,redirected,proceeded,m239,m238,rev,rv,rroom,rlimit,h.fixed.stack]
    have ok240 : c.access (c.a.input+48) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨48, _safe, by decide, rfl⟩))⟩)
    have value240 : loadWord p m240 (c.a.input+48) = c.a.q.event 48 := by
      exact h.fixed.inputs.owns191_193  _seen _safe
    let m241 := advanceRegister c.base 240 m240 .x15 (c.a.q.event 48)
    obtain ⟨h240,l241⟩ := l240.load (j:=241) (ptr:=c.a.input) (a:=c.a.input+48) (word:=c.a.q.event 48) e
      (.Regidx 10) (.Regidx 15) 48 .x15 id rfl ok240 (e.readAligned _ _ ok240) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p240_10)) value240 put15 rfl (by decide) rfl
    have r240 : Recorded c (event c.base 240 (some (c.a.input+48,8))) m240 m241 := by
      apply h240.recorded
      change event c.base 240 ((m240.regs.get? .x10).map fun a => (a+48#64,8)) = _
      rw [p240_10]; rfl
    have p241_17 : m241.regs.get? .x17 = some (c.a.q.state 688) := by
      simp (disch := decide) only [m241,m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p241_15 : m241.regs.get? .x15 = some (c.a.q.event 48) := by
      simp (disch := decide) only [m241,m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run241 := (stepBranch (j:=278) (k:=242) e l241 148
      (.Regidx 17) (.Regidx 15) .BLTU (c.a.q.state 688) (c.a.q.event 48) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p241_17)) (reg15 _ _ ((prepare_read (by decide)).trans p241_15))).1
    have test241 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.state 688) (c.a.q.event 48) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test241] at run241
    let m242 := proceed c.base 241 m241
    obtain ⟨h241,l242⟩ := l241.fall (j:=242) e rfl run241
    have r241 : Recorded c (event c.base 241) m241 m242 := h241.recorded rfl
    refine ⟨m242, (r238 (r239 (r240 (r241 (.done _))))), h.fixed.update l242.stable ?_ l242.loaded rfl, l242.pc, ?_⟩
    · simp (disch := decide) only [m242,m241,m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack]
    simp (disch := decide) only [regs195,m242,m241,m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,rev,rv,rroom,rlimit,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock195 (e : Boundary c p s) : Advances c p s (.g195) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 242) := h.pc
  have _regs : t.regs.get? .x15 = some (c.a.q.event 48) ∧ t.regs.get? .x16 = some ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) - c.a.q.event 40) &&& 0xfffffffffffffff8#64)) := h.values
  rcases _regs with ⟨rv,rroom⟩
  let m242 := t
  have l242 : Live c p s m242 242 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 242 none] u ∧ AtGate c p s x u (if (((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64) < c.a.q.event 48 then .bad else .g196)
  split
  · rename_i hb
    have p242_16 : m242.regs.get? .x16 = some ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m242,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p242_15 : m242.regs.get? .x15 = some (c.a.q.event 48) := by
      simp (disch := decide) only [m242,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run242 := (stepBranch (j:=278) (k:=243) e l242 144
      (.Regidx 16) (.Regidx 15) .BLTU ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64)) (c.a.q.event 48) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p242_16)) (reg15 _ _ ((prepare_read (by decide)).trans p242_15))).1
    have test242 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64)) (c.a.q.event 48) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test242] at run242
    let m278 := redirect c.base 242 278 m242
    obtain ⟨h242,l278⟩ := l242.taken (j:=278) e run242
    have r242 : Recorded c (event c.base 242) m242 m278 := h242.recorded rfl
    refine ⟨m278, (r242 (.done _)), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m242,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m242,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p242_16 : m242.regs.get? .x16 = some ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64)) := by
      simp (disch := decide) only [m242,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p242_15 : m242.regs.get? .x15 = some (c.a.q.event 48) := by
      simp (disch := decide) only [m242,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run242 := (stepBranch (j:=278) (k:=243) e l242 144
      (.Regidx 16) (.Regidx 15) .BLTU ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64)) (c.a.q.event 48) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p242_16)) (reg15 _ _ ((prepare_read (by decide)).trans p242_15))).1
    have test242 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 18446744073709551608#64) - c.a.q.event 32) &&& 18446744073709551608#64) - c.a.q.event 40) &&& 18446744073709551608#64)) (c.a.q.event 48) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test242] at run242
    let m243 := proceed c.base 242 m242
    obtain ⟨h242,l243⟩ := l242.fall (j:=243) e rfl run242
    have r242 : Recorded c (event c.base 242) m242 m243 := h242.recorded rfl
    refine ⟨m243, (r242 (.done _)), h.fixed.update l243.stable ?_ l243.loaded rfl, l243.pc, ?_⟩
    · simp (disch := decide) only [m243,m242,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack]
    simp (disch := decide) only [regs196,m243,m242,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock196 (e : Boundary c p s) : Advances c p s (.g196) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 243) := h.pc
  have _regs : True := h.values
  let m243 := t
  have l243 : Live c p s m243 243 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 243 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 243 280 m243
  obtain ⟨h243,l280⟩ := stepJump (j:=280) e l243 148 rfl rfl
  have r243 : Recorded c (event c.base 243) m243 m280 := h243.recorded rfl
  refine ⟨m280, (r243 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m243,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m243,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock198 (e : Boundary c p s) : Advances c p s (.g198) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 244) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m244 := t
  have l244 : Live c p s m244 244 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 244 none, event c.base 245 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 23#64 then .g210 else .g199)
  split
  · rename_i hb
    have ex244 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 244 m244) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 23
      rfl (put5 _ _)
    let m245 := advanceRegister c.base 244 m244 .x5 (23#64)
    obtain ⟨h244,l245⟩ := l244.writeReg (j:=245) e .x5 (23#64) rfl (by decide) rfl ex244
    have r244 : Recorded c (event c.base 244) m244 m245 := h244.recorded rfl
    have p245_14 : m245.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m245,m244,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p245_5 : m245.regs.get? .x5 = some (23#64) := by
      simp (disch := decide) only [m245,m244,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run245 := (stepBranch (j:=261) (k:=246) e l245 64
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (23#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p245_14)) (reg5 _ _ ((prepare_read (by decide)).trans p245_5))).1
    have test245 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (23#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test245] at run245
    let m261 := redirect c.base 245 261 m245
    obtain ⟨h245,l261⟩ := l245.taken (j:=261) e run245
    have r245 : Recorded c (event c.base 245) m245 m261 := h245.recorded rfl
    refine ⟨m261, (r244 (r245 (.done _))), h.fixed.update l261.stable ?_ l261.loaded rfl, l261.pc, ?_⟩
    · simp (disch := decide) only [m261,m245,m244,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs210,m261,m245,m244,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex244 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 244 m244) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 23
      rfl (put5 _ _)
    let m245 := advanceRegister c.base 244 m244 .x5 (23#64)
    obtain ⟨h244,l245⟩ := l244.writeReg (j:=245) e .x5 (23#64) rfl (by decide) rfl ex244
    have r244 : Recorded c (event c.base 244) m244 m245 := h244.recorded rfl
    have p245_14 : m245.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m245,m244,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p245_5 : m245.regs.get? .x5 = some (23#64) := by
      simp (disch := decide) only [m245,m244,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run245 := (stepBranch (j:=261) (k:=246) e l245 64
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (23#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p245_14)) (reg5 _ _ ((prepare_read (by decide)).trans p245_5))).1
    have test245 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (23#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test245] at run245
    let m246 := proceed c.base 245 m245
    obtain ⟨h245,l246⟩ := l245.fall (j:=246) e rfl run245
    have r245 : Recorded c (event c.base 245) m245 m246 := h245.recorded rfl
    refine ⟨m246, (r244 (r245 (.done _))), h.fixed.update l246.stable ?_ l246.loaded rfl, l246.pc, ?_⟩
    · simp (disch := decide) only [m246,m245,m244,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs199,m246,m245,m244,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock199 (e : Boundary c p s) : Advances c p s (.g199) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 246) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m246 := t
  have l246 : Live c p s m246 246 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 246 none, event c.base 247 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 40#64 then .bad else .g200)
  split
  · rename_i hb
    have ex246 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 246 m246) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 40
      rfl (put5 _ _)
    let m247 := advanceRegister c.base 246 m246 .x5 (40#64)
    obtain ⟨h246,l247⟩ := l246.writeReg (j:=247) e .x5 (40#64) rfl (by decide) rfl ex246
    have r246 : Recorded c (event c.base 246) m246 m247 := h246.recorded rfl
    have p247_13 : m247.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m247,m246,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p247_5 : m247.regs.get? .x5 = some (40#64) := by
      simp (disch := decide) only [m247,m246,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run247 := (stepBranch (j:=278) (k:=248) e l247 124
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (40#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p247_13)) (reg5 _ _ ((prepare_read (by decide)).trans p247_5))).1
    have test247 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (40#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test247] at run247
    let m278 := redirect c.base 247 278 m247
    obtain ⟨h247,l278⟩ := l247.taken (j:=278) e run247
    have r247 : Recorded c (event c.base 247) m247 m278 := h247.recorded rfl
    refine ⟨m278, (r246 (r247 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m247,m246,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m247,m246,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex246 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 246 m246) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 40
      rfl (put5 _ _)
    let m247 := advanceRegister c.base 246 m246 .x5 (40#64)
    obtain ⟨h246,l247⟩ := l246.writeReg (j:=247) e .x5 (40#64) rfl (by decide) rfl ex246
    have r246 : Recorded c (event c.base 246) m246 m247 := h246.recorded rfl
    have p247_13 : m247.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m247,m246,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p247_5 : m247.regs.get? .x5 = some (40#64) := by
      simp (disch := decide) only [m247,m246,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run247 := (stepBranch (j:=278) (k:=248) e l247 124
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (40#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p247_13)) (reg5 _ _ ((prepare_read (by decide)).trans p247_5))).1
    have test247 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (40#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test247] at run247
    let m248 := proceed c.base 247 m247
    obtain ⟨h247,l248⟩ := l247.fall (j:=248) e rfl run247
    have r247 : Recorded c (event c.base 247) m247 m248 := h247.recorded rfl
    refine ⟨m248, (r246 (r247 (.done _))), h.fixed.update l248.stable ?_ l248.loaded rfl, l248.pc, ?_⟩
    · simp (disch := decide) only [m248,m247,m246,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs200,m248,m247,m246,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock200 (e : Boundary c p s) : Advances c p s (.g200) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 248) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m248 := t
  have l248 : Live c p s m248 248 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 248 (some (c.a.input + word 24,8)), event c.base 249 none, event c.base 250 none] u ∧ AtGate c p s x u (if c.a.q.event 24 < 1#64 then .bad else .g202)
  split
  · rename_i hb
    have p248_10 : m248.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m248,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok248 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value248 : loadWord p m248 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns200_200  _seen _safe
    let m249 := advanceRegister c.base 248 m248 .x15 (c.a.q.event 24)
    obtain ⟨h248,l249⟩ := l248.load (j:=249) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok248 (e.readAligned _ _ ok248) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p248_10)) value248 put15 rfl (by decide) rfl
    have r248 : Recorded c (event c.base 248 (some (c.a.input+24,8))) m248 m249 := by
      apply h248.recorded
      change event c.base 248 ((m248.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p248_10]; rfl
    have ex249 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 249 m249) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m250 := advanceRegister c.base 249 m249 .x5 (1#64)
    obtain ⟨h249,l250⟩ := l249.writeReg (j:=250) e .x5 (1#64) rfl (by decide) rfl ex249
    have r249 : Recorded c (event c.base 249) m249 m250 := h249.recorded rfl
    have p250_15 : m250.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p250_5 : m250.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run250 := (stepBranch (j:=278) (k:=251) e l250 112
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 24) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p250_15)) (reg5 _ _ ((prepare_read (by decide)).trans p250_5))).1
    have test250 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 24) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test250] at run250
    let m278 := redirect c.base 250 278 m250
    obtain ⟨h250,l278⟩ := l250.taken (j:=278) e run250
    have r250 : Recorded c (event c.base 250) m250 m278 := h250.recorded rfl
    refine ⟨m278, (r248 (r249 (r250 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p248_10 : m248.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m248,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok248 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value248 : loadWord p m248 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns200_200  _seen _safe
    let m249 := advanceRegister c.base 248 m248 .x15 (c.a.q.event 24)
    obtain ⟨h248,l249⟩ := l248.load (j:=249) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok248 (e.readAligned _ _ ok248) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p248_10)) value248 put15 rfl (by decide) rfl
    have r248 : Recorded c (event c.base 248 (some (c.a.input+24,8))) m248 m249 := by
      apply h248.recorded
      change event c.base 248 ((m248.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p248_10]; rfl
    have ex249 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 249 m249) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m250 := advanceRegister c.base 249 m249 .x5 (1#64)
    obtain ⟨h249,l250⟩ := l249.writeReg (j:=250) e .x5 (1#64) rfl (by decide) rfl ex249
    have r249 : Recorded c (event c.base 249) m249 m250 := h249.recorded rfl
    have p250_15 : m250.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p250_5 : m250.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run250 := (stepBranch (j:=278) (k:=251) e l250 112
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 24) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p250_15)) (reg5 _ _ ((prepare_read (by decide)).trans p250_5))).1
    have test250 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 24) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test250] at run250
    let m251 := proceed c.base 250 m250
    obtain ⟨h250,l251⟩ := l250.fall (j:=251) e rfl run250
    have r250 : Recorded c (event c.base 250) m250 m251 := h250.recorded rfl
    refine ⟨m251, (r248 (r249 (r250 (.done _)))), h.fixed.update l251.stable ?_ l251.loaded rfl, l251.pc, ?_⟩
    · simp (disch := decide) only [m251,m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs202,m251,m250,m249,m248,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock202 (e : Boundary c p s) : Advances c p s (.g202) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 251) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24) := h.values
  rcases _regs with ⟨rev,rsz,rv⟩
  let m251 := t
  have l251 : Live c p s m251 251 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 251 none, event c.base 252 none] u ∧ AtGate c p s x u (if c.a.q.event 24 ≥ 3#64 then .bad else .g203)
  split
  · rename_i hb
    have ex251 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 251 m251) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
      rfl (put5 _ _)
    let m252 := advanceRegister c.base 251 m251 .x5 (3#64)
    obtain ⟨h251,l252⟩ := l251.writeReg (j:=252) e .x5 (3#64) rfl (by decide) rfl ex251
    have r251 : Recorded c (event c.base 251) m251 m252 := h251.recorded rfl
    have p252_15 : m252.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m252,m251,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p252_5 : m252.regs.get? .x5 = some (3#64) := by
      simp (disch := decide) only [m252,m251,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run252 := (stepBranch (j:=278) (k:=253) e l252 104
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (3#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p252_15)) (reg5 _ _ ((prepare_read (by decide)).trans p252_5))).1
    have test252 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (3#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test252] at run252
    let m278 := redirect c.base 252 278 m252
    obtain ⟨h252,l278⟩ := l252.taken (j:=278) e run252
    have r252 : Recorded c (event c.base 252) m252 m278 := h252.recorded rfl
    refine ⟨m278, (r251 (r252 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m252,m251,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m252,m251,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex251 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 251 m251) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
      rfl (put5 _ _)
    let m252 := advanceRegister c.base 251 m251 .x5 (3#64)
    obtain ⟨h251,l252⟩ := l251.writeReg (j:=252) e .x5 (3#64) rfl (by decide) rfl ex251
    have r251 : Recorded c (event c.base 251) m251 m252 := h251.recorded rfl
    have p252_15 : m252.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m252,m251,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p252_5 : m252.regs.get? .x5 = some (3#64) := by
      simp (disch := decide) only [m252,m251,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run252 := (stepBranch (j:=278) (k:=253) e l252 104
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (3#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p252_15)) (reg5 _ _ ((prepare_read (by decide)).trans p252_5))).1
    have test252 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (3#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test252] at run252
    let m253 := proceed c.base 252 m252
    obtain ⟨h252,l253⟩ := l252.fall (j:=253) e rfl run252
    have r252 : Recorded c (event c.base 252) m252 m253 := h252.recorded rfl
    refine ⟨m253, (r251 (r252 (.done _))), h.fixed.update l253.stable ?_ l253.loaded rfl, l253.pc, ?_⟩
    · simp (disch := decide) only [m253,m252,m251,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs203,m253,m252,m251,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
