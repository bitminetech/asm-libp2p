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

theorem advanceBlock203 (e : Boundary c p s) : Advances c p s (.g203) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 253) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m253 := t
  have l253 : Live c p s m253 253 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 253 (some (c.a.input + word 32,8)), event c.base 254 none, event c.base 255 none] u ∧ AtGate c p s x u (if c.a.q.event 32 < 1#64 then .bad else .g205)
  split
  · rename_i hb
    have p253_10 : m253.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m253,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok253 : c.access (c.a.input+32) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨32, _safe, by decide, rfl⟩))⟩)
    have value253 : loadWord p m253 (c.a.input+32) = c.a.q.event 32 := by
      exact h.fixed.inputs.owns203_203  _seen _safe
    let m254 := advanceRegister c.base 253 m253 .x15 (c.a.q.event 32)
    obtain ⟨h253,l254⟩ := l253.load (j:=254) (ptr:=c.a.input) (a:=c.a.input+32) (word:=c.a.q.event 32) e
      (.Regidx 10) (.Regidx 15) 32 .x15 id rfl ok253 (e.readAligned _ _ ok253) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p253_10)) value253 put15 rfl (by decide) rfl
    have r253 : Recorded c (event c.base 253 (some (c.a.input+32,8))) m253 m254 := by
      apply h253.recorded
      change event c.base 253 ((m253.regs.get? .x10).map fun a => (a+32#64,8)) = _
      rw [p253_10]; rfl
    have ex254 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 254 m254) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m255 := advanceRegister c.base 254 m254 .x5 (1#64)
    obtain ⟨h254,l255⟩ := l254.writeReg (j:=255) e .x5 (1#64) rfl (by decide) rfl ex254
    have r254 : Recorded c (event c.base 254) m254 m255 := h254.recorded rfl
    have p255_15 : m255.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m255,m254,m253,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p255_5 : m255.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m255,m254,m253,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run255 := (stepBranch (j:=278) (k:=256) e l255 92
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 32) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p255_15)) (reg5 _ _ ((prepare_read (by decide)).trans p255_5))).1
    have test255 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 32) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test255] at run255
    let m278 := redirect c.base 255 278 m255
    obtain ⟨h255,l278⟩ := l255.taken (j:=278) e run255
    have r255 : Recorded c (event c.base 255) m255 m278 := h255.recorded rfl
    refine ⟨m278, (r253 (r254 (r255 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m255,m254,m253,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m255,m254,m253,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p253_10 : m253.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m253,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok253 : c.access (c.a.input+32) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨32, _safe, by decide, rfl⟩))⟩)
    have value253 : loadWord p m253 (c.a.input+32) = c.a.q.event 32 := by
      exact h.fixed.inputs.owns203_203  _seen _safe
    let m254 := advanceRegister c.base 253 m253 .x15 (c.a.q.event 32)
    obtain ⟨h253,l254⟩ := l253.load (j:=254) (ptr:=c.a.input) (a:=c.a.input+32) (word:=c.a.q.event 32) e
      (.Regidx 10) (.Regidx 15) 32 .x15 id rfl ok253 (e.readAligned _ _ ok253) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p253_10)) value253 put15 rfl (by decide) rfl
    have r253 : Recorded c (event c.base 253 (some (c.a.input+32,8))) m253 m254 := by
      apply h253.recorded
      change event c.base 253 ((m253.regs.get? .x10).map fun a => (a+32#64,8)) = _
      rw [p253_10]; rfl
    have ex254 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 254 m254) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m255 := advanceRegister c.base 254 m254 .x5 (1#64)
    obtain ⟨h254,l255⟩ := l254.writeReg (j:=255) e .x5 (1#64) rfl (by decide) rfl ex254
    have r254 : Recorded c (event c.base 254) m254 m255 := h254.recorded rfl
    have p255_15 : m255.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m255,m254,m253,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p255_5 : m255.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m255,m254,m253,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run255 := (stepBranch (j:=278) (k:=256) e l255 92
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 32) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p255_15)) (reg5 _ _ ((prepare_read (by decide)).trans p255_5))).1
    have test255 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 32) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test255] at run255
    let m256 := proceed c.base 255 m255
    obtain ⟨h255,l256⟩ := l255.fall (j:=256) e rfl run255
    have r255 : Recorded c (event c.base 255) m255 m256 := h255.recorded rfl
    refine ⟨m256, (r253 (r254 (r255 (.done _)))), h.fixed.update l256.stable ?_ l256.loaded rfl, l256.pc, ?_⟩
    · simp (disch := decide) only [m256,m255,m254,m253,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs205,m256,m255,m254,m253,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock205 (e : Boundary c p s) : Advances c p s (.g205) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 256) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m256 := t
  have l256 : Live c p s m256 256 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 256 none, event c.base 257 none] u ∧ AtGate c p s x u (if c.a.q.event 32 ≥ 257#64 then .bad else .g206)
  split
  · rename_i hb
    have ex256 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 256 m256) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m257 := advanceRegister c.base 256 m256 .x5 (257#64)
    obtain ⟨h256,l257⟩ := l256.writeReg (j:=257) e .x5 (257#64) rfl (by decide) rfl ex256
    have r256 : Recorded c (event c.base 256) m256 m257 := h256.recorded rfl
    have p257_15 : m257.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m257,m256,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p257_5 : m257.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m257,m256,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run257 := (stepBranch (j:=278) (k:=258) e l257 84
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 32) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p257_15)) (reg5 _ _ ((prepare_read (by decide)).trans p257_5))).1
    have test257 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 32) (257#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test257] at run257
    let m278 := redirect c.base 257 278 m257
    obtain ⟨h257,l278⟩ := l257.taken (j:=278) e run257
    have r257 : Recorded c (event c.base 257) m257 m278 := h257.recorded rfl
    refine ⟨m278, (r256 (r257 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m257,m256,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m257,m256,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex256 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 256 m256) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m257 := advanceRegister c.base 256 m256 .x5 (257#64)
    obtain ⟨h256,l257⟩ := l256.writeReg (j:=257) e .x5 (257#64) rfl (by decide) rfl ex256
    have r256 : Recorded c (event c.base 256) m256 m257 := h256.recorded rfl
    have p257_15 : m257.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m257,m256,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p257_5 : m257.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m257,m256,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run257 := (stepBranch (j:=278) (k:=258) e l257 84
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 32) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p257_15)) (reg5 _ _ ((prepare_read (by decide)).trans p257_5))).1
    have test257 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 32) (257#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test257] at run257
    let m258 := proceed c.base 257 m257
    obtain ⟨h257,l258⟩ := l257.fall (j:=258) e rfl run257
    have r257 : Recorded c (event c.base 257) m257 m258 := h257.recorded rfl
    refine ⟨m258, (r256 (r257 (.done _))), h.fixed.update l258.stable ?_ l258.loaded rfl, l258.pc, ?_⟩
    · simp (disch := decide) only [m258,m257,m256,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs206,m258,m257,m256,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock206 (e : Boundary c p s) : Advances c p s (.g206) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 258) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m258 := t
  have l258 : Live c p s m258 258 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 258 none, event c.base 259 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 40#64) < c.a.q.event 32 then .bad else .g208)
  split
  · rename_i hb
    have p258_13 : m258.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m258,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex258 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 258 m258) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4056
      (reg13 _ _ ((prepare_read (by decide)).trans p258_13)) (put16 _ _)
    have sub258 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4056 = a - 40#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4056#12) = -40#64 from rfl)
    rw [sub258] at ex258
    let m259 := advanceRegister c.base 258 m258 .x16 ((c.a.q.event 0 - 40#64))
    obtain ⟨h258,l259⟩ := l258.writeReg (j:=259) e .x16 ((c.a.q.event 0 - 40#64)) rfl (by decide) rfl ex258
    have r258 : Recorded c (event c.base 258) m258 m259 := h258.recorded rfl
    have p259_16 : m259.regs.get? .x16 = some ((c.a.q.event 0 - 40#64)) := by
      simp (disch := decide) only [m259,m258,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p259_15 : m259.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m259,m258,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run259 := (stepBranch (j:=278) (k:=260) e l259 76
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 40#64)) (c.a.q.event 32) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p259_16)) (reg15 _ _ ((prepare_read (by decide)).trans p259_15))).1
    have test259 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 40#64)) (c.a.q.event 32) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test259] at run259
    let m278 := redirect c.base 259 278 m259
    obtain ⟨h259,l278⟩ := l259.taken (j:=278) e run259
    have r259 : Recorded c (event c.base 259) m259 m278 := h259.recorded rfl
    refine ⟨m278, (r258 (r259 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m259,m258,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m259,m258,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p258_13 : m258.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m258,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex258 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 258 m258) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4056
      (reg13 _ _ ((prepare_read (by decide)).trans p258_13)) (put16 _ _)
    have sub258 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4056 = a - 40#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4056#12) = -40#64 from rfl)
    rw [sub258] at ex258
    let m259 := advanceRegister c.base 258 m258 .x16 ((c.a.q.event 0 - 40#64))
    obtain ⟨h258,l259⟩ := l258.writeReg (j:=259) e .x16 ((c.a.q.event 0 - 40#64)) rfl (by decide) rfl ex258
    have r258 : Recorded c (event c.base 258) m258 m259 := h258.recorded rfl
    have p259_16 : m259.regs.get? .x16 = some ((c.a.q.event 0 - 40#64)) := by
      simp (disch := decide) only [m259,m258,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p259_15 : m259.regs.get? .x15 = some (c.a.q.event 32) := by
      simp (disch := decide) only [m259,m258,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run259 := (stepBranch (j:=278) (k:=260) e l259 76
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 40#64)) (c.a.q.event 32) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p259_16)) (reg15 _ _ ((prepare_read (by decide)).trans p259_15))).1
    have test259 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 40#64)) (c.a.q.event 32) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test259] at run259
    let m260 := proceed c.base 259 m259
    obtain ⟨h259,l260⟩ := l259.fall (j:=260) e rfl run259
    have r259 : Recorded c (event c.base 259) m259 m260 := h259.recorded rfl
    refine ⟨m260, (r258 (r259 (.done _))), h.fixed.update l260.stable ?_ l260.loaded rfl, l260.pc, ?_⟩
    · simp (disch := decide) only [m260,m259,m258,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs208,m260,m259,m258,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock208 (e : Boundary c p s) : Advances c p s (.g208) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 260) := h.pc
  have _regs : True := h.values
  let m260 := t
  have l260 : Live c p s m260 260 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 260 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 260 280 m260
  obtain ⟨h260,l280⟩ := stepJump (j:=280) e l260 80 rfl rfl
  have r260 : Recorded c (event c.base 260) m260 m280 := h260.recorded rfl
  refine ⟨m280, (r260 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m260,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m260,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock210 (e : Boundary c p s) : Advances c p s (.g210) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 261) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m261 := t
  have l261 : Live c p s m261 261 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 261 none, event c.base 262 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 24#64 then .bad else .g211)
  split
  · rename_i hb
    have ex261 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 261 m261) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 24
      rfl (put5 _ _)
    let m262 := advanceRegister c.base 261 m261 .x5 (24#64)
    obtain ⟨h261,l262⟩ := l261.writeReg (j:=262) e .x5 (24#64) rfl (by decide) rfl ex261
    have r261 : Recorded c (event c.base 261) m261 m262 := h261.recorded rfl
    have p262_14 : m262.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m262,m261,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p262_5 : m262.regs.get? .x5 = some (24#64) := by
      simp (disch := decide) only [m262,m261,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run262 := (stepBranch (j:=278) (k:=263) e l262 64
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (24#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p262_14)) (reg5 _ _ ((prepare_read (by decide)).trans p262_5))).1
    have test262 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (24#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test262] at run262
    let m278 := redirect c.base 262 278 m262
    obtain ⟨h262,l278⟩ := l262.taken (j:=278) e run262
    have r262 : Recorded c (event c.base 262) m262 m278 := h262.recorded rfl
    refine ⟨m278, (r261 (r262 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m262,m261,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m262,m261,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex261 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 261 m261) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 24
      rfl (put5 _ _)
    let m262 := advanceRegister c.base 261 m261 .x5 (24#64)
    obtain ⟨h261,l262⟩ := l261.writeReg (j:=262) e .x5 (24#64) rfl (by decide) rfl ex261
    have r261 : Recorded c (event c.base 261) m261 m262 := h261.recorded rfl
    have p262_14 : m262.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m262,m261,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p262_5 : m262.regs.get? .x5 = some (24#64) := by
      simp (disch := decide) only [m262,m261,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run262 := (stepBranch (j:=278) (k:=263) e l262 64
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (24#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p262_14)) (reg5 _ _ ((prepare_read (by decide)).trans p262_5))).1
    have test262 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (24#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test262] at run262
    let m263 := proceed c.base 262 m262
    obtain ⟨h262,l263⟩ := l262.fall (j:=263) e rfl run262
    have r262 : Recorded c (event c.base 262) m262 m263 := h262.recorded rfl
    refine ⟨m263, (r261 (r262 (.done _))), h.fixed.update l263.stable ?_ l263.loaded rfl, l263.pc, ?_⟩
    · simp (disch := decide) only [m263,m262,m261,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs211,m263,m262,m261,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock211 (e : Boundary c p s) : Advances c p s (.g211) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 263) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m263 := t
  have l263 : Live c p s m263 263 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 263 none, event c.base 264 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 64#64 then .bad else .g212)
  split
  · rename_i hb
    have ex263 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 263 m263) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 64
      rfl (put5 _ _)
    let m264 := advanceRegister c.base 263 m263 .x5 (64#64)
    obtain ⟨h263,l264⟩ := l263.writeReg (j:=264) e .x5 (64#64) rfl (by decide) rfl ex263
    have r263 : Recorded c (event c.base 263) m263 m264 := h263.recorded rfl
    have p264_13 : m264.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m264,m263,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p264_5 : m264.regs.get? .x5 = some (64#64) := by
      simp (disch := decide) only [m264,m263,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run264 := (stepBranch (j:=278) (k:=265) e l264 56
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (64#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p264_13)) (reg5 _ _ ((prepare_read (by decide)).trans p264_5))).1
    have test264 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (64#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test264] at run264
    let m278 := redirect c.base 264 278 m264
    obtain ⟨h264,l278⟩ := l264.taken (j:=278) e run264
    have r264 : Recorded c (event c.base 264) m264 m278 := h264.recorded rfl
    refine ⟨m278, (r263 (r264 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m264,m263,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m264,m263,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex263 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 263 m263) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 64
      rfl (put5 _ _)
    let m264 := advanceRegister c.base 263 m263 .x5 (64#64)
    obtain ⟨h263,l264⟩ := l263.writeReg (j:=264) e .x5 (64#64) rfl (by decide) rfl ex263
    have r263 : Recorded c (event c.base 263) m263 m264 := h263.recorded rfl
    have p264_13 : m264.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m264,m263,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p264_5 : m264.regs.get? .x5 = some (64#64) := by
      simp (disch := decide) only [m264,m263,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run264 := (stepBranch (j:=278) (k:=265) e l264 56
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (64#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p264_13)) (reg5 _ _ ((prepare_read (by decide)).trans p264_5))).1
    have test264 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (64#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test264] at run264
    let m265 := proceed c.base 264 m264
    obtain ⟨h264,l265⟩ := l264.fall (j:=265) e rfl run264
    have r264 : Recorded c (event c.base 264) m264 m265 := h264.recorded rfl
    refine ⟨m265, (r263 (r264 (.done _))), h.fixed.update l265.stable ?_ l265.loaded rfl, l265.pc, ?_⟩
    · simp (disch := decide) only [m265,m264,m263,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs212,m265,m264,m263,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock212 (e : Boundary c p s) : Advances c p s (.g212) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 265) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m265 := t
  have l265 : Live c p s m265 265 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 265 (some (c.a.state + word 1520,8)), event c.base 266 none] u ∧ AtGate c p s x u (if c.a.q.state 1520 = 0#64 then .bad else .g214)
  split
  · rename_i hb
    have p265_12 : m265.regs.get? .x12 = some (c.a.state) := by
      simp (disch := decide) only [m265,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok265 : c.access (c.a.state+1520) 8 := (.inl ⟨rfl, .inr (.inr (.inr ⟨1520, by decide, by decide, rfl⟩))⟩)
    have value265 : loadWord p m265 (c.a.state+1520) = c.a.q.state 1520 := by
      exact h.fixed.inputs.owns212_212  _seen _safe
    let m266 := advanceRegister c.base 265 m265 .x15 (c.a.q.state 1520)
    obtain ⟨h265,l266⟩ := l265.load (j:=266) (ptr:=c.a.state) (a:=c.a.state+1520) (word:=c.a.q.state 1520) e
      (.Regidx 12) (.Regidx 15) 1520 .x15 id rfl ok265 (e.readAligned _ _ ok265) rfl
      (reg12 _ _ ((prepare_read (by decide)).trans p265_12)) value265 put15 rfl (by decide) rfl
    have r265 : Recorded c (event c.base 265 (some (c.a.state+1520,8))) m265 m266 := by
      apply h265.recorded
      change event c.base 265 ((m265.regs.get? .x12).map fun a => (a+1520#64,8)) = _
      rw [p265_12]; rfl
    have p266_15 : m266.regs.get? .x15 = some (c.a.q.state 1520) := by
      simp (disch := decide) only [m266,m265,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run266 := (stepBranch (j:=278) (k:=267) e l266 48
      (.Regidx 15) (.Regidx 0) .BEQ (c.a.q.state 1520) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p266_15)) rfl).1
    have test266 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.a.q.state 1520) (0#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test266] at run266
    let m278 := redirect c.base 266 278 m266
    obtain ⟨h266,l278⟩ := l266.taken (j:=278) e run266
    have r266 : Recorded c (event c.base 266) m266 m278 := h266.recorded rfl
    refine ⟨m278, (r265 (r266 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m266,m265,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m266,m265,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p265_12 : m265.regs.get? .x12 = some (c.a.state) := by
      simp (disch := decide) only [m265,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok265 : c.access (c.a.state+1520) 8 := (.inl ⟨rfl, .inr (.inr (.inr ⟨1520, by decide, by decide, rfl⟩))⟩)
    have value265 : loadWord p m265 (c.a.state+1520) = c.a.q.state 1520 := by
      exact h.fixed.inputs.owns212_212  _seen _safe
    let m266 := advanceRegister c.base 265 m265 .x15 (c.a.q.state 1520)
    obtain ⟨h265,l266⟩ := l265.load (j:=266) (ptr:=c.a.state) (a:=c.a.state+1520) (word:=c.a.q.state 1520) e
      (.Regidx 12) (.Regidx 15) 1520 .x15 id rfl ok265 (e.readAligned _ _ ok265) rfl
      (reg12 _ _ ((prepare_read (by decide)).trans p265_12)) value265 put15 rfl (by decide) rfl
    have r265 : Recorded c (event c.base 265 (some (c.a.state+1520,8))) m265 m266 := by
      apply h265.recorded
      change event c.base 265 ((m265.regs.get? .x12).map fun a => (a+1520#64,8)) = _
      rw [p265_12]; rfl
    have p266_15 : m266.regs.get? .x15 = some (c.a.q.state 1520) := by
      simp (disch := decide) only [m266,m265,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run266 := (stepBranch (j:=278) (k:=267) e l266 48
      (.Regidx 15) (.Regidx 0) .BEQ (c.a.q.state 1520) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p266_15)) rfl).1
    have test266 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.a.q.state 1520) (0#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test266] at run266
    let m267 := proceed c.base 266 m266
    obtain ⟨h266,l267⟩ := l266.fall (j:=267) e rfl run266
    have r266 : Recorded c (event c.base 266) m266 m267 := h266.recorded rfl
    refine ⟨m267, (r265 (r266 (.done _))), h.fixed.update l267.stable ?_ l267.loaded rfl, l267.pc, ?_⟩
    · simp (disch := decide) only [m267,m266,m265,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs214,m267,m266,m265,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock214 (e : Boundary c p s) : Advances c p s (.g214) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 267) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m267 := t
  have l267 : Live c p s m267 267 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 267 none, event c.base 268 none, event c.base 269 none, event c.base 270 none] u ∧ AtGate c p s x u (if c.a.q.event 0 ≥ 65601#64 then .bad else .g215)
  split
  · rename_i hb
    have ex267 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 267 m267) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m268 := advanceRegister c.base 267 m267 .x5 (1#64)
    obtain ⟨h267,l268⟩ := l267.writeReg (j:=268) e .x5 (1#64) rfl (by decide) rfl ex267
    have r267 : Recorded c (event c.base 267) m267 m268 := h267.recorded rfl
    have p268_5 : m268.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m268,advance_known,advance_other,store_other,redirected,proceeded,m267,rev,rsz,h.fixed.stack]
    have ex268 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 268 m268) _ (.Regidx 5) (.Regidx 5) .SLLI (1#64) 16
      (reg5 _ _ ((prepare_read (by decide)).trans p268_5)) (put5 _ _)
    let m269 := advanceRegister c.base 268 m268 .x5 (65536#64)
    obtain ⟨h268,l269⟩ := l268.writeReg (j:=269) e .x5 (65536#64) rfl (by decide) rfl ex268
    have r268 : Recorded c (event c.base 268) m268 m269 := h268.recorded rfl
    have p269_5 : m269.regs.get? .x5 = some (65536#64) := by
      simp (disch := decide) only [m269,advance_known,advance_other,store_other,redirected,proceeded,m268,m267,rev,rsz,h.fixed.stack]
    have ex269 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 269 m269) _ (.Regidx 5) (.Regidx 5) .ADDI (65536#64) 65
      (reg5 _ _ ((prepare_read (by decide)).trans p269_5)) (put5 _ _)
    let m270 := advanceRegister c.base 269 m269 .x5 (65601#64)
    obtain ⟨h269,l270⟩ := l269.writeReg (j:=270) e .x5 (65601#64) rfl (by decide) rfl ex269
    have r269 : Recorded c (event c.base 269) m269 m270 := h269.recorded rfl
    have p270_13 : m270.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m270,m269,m268,m267,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p270_5 : m270.regs.get? .x5 = some (65601#64) := by
      simp (disch := decide) only [m270,m269,m268,m267,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run270 := (stepBranch (j:=278) (k:=271) e l270 32
      (.Regidx 13) (.Regidx 5) .BGEU (c.a.q.event 0) (65601#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p270_13)) (reg5 _ _ ((prepare_read (by decide)).trans p270_5))).1
    have test270 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 0) (65601#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test270] at run270
    let m278 := redirect c.base 270 278 m270
    obtain ⟨h270,l278⟩ := l270.taken (j:=278) e run270
    have r270 : Recorded c (event c.base 270) m270 m278 := h270.recorded rfl
    refine ⟨m278, (r267 (r268 (r269 (r270 (.done _))))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m270,m269,m268,m267,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m270,m269,m268,m267,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex267 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 267 m267) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m268 := advanceRegister c.base 267 m267 .x5 (1#64)
    obtain ⟨h267,l268⟩ := l267.writeReg (j:=268) e .x5 (1#64) rfl (by decide) rfl ex267
    have r267 : Recorded c (event c.base 267) m267 m268 := h267.recorded rfl
    have p268_5 : m268.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m268,advance_known,advance_other,store_other,redirected,proceeded,m267,rev,rsz,h.fixed.stack]
    have ex268 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 268 m268) _ (.Regidx 5) (.Regidx 5) .SLLI (1#64) 16
      (reg5 _ _ ((prepare_read (by decide)).trans p268_5)) (put5 _ _)
    let m269 := advanceRegister c.base 268 m268 .x5 (65536#64)
    obtain ⟨h268,l269⟩ := l268.writeReg (j:=269) e .x5 (65536#64) rfl (by decide) rfl ex268
    have r268 : Recorded c (event c.base 268) m268 m269 := h268.recorded rfl
    have p269_5 : m269.regs.get? .x5 = some (65536#64) := by
      simp (disch := decide) only [m269,advance_known,advance_other,store_other,redirected,proceeded,m268,m267,rev,rsz,h.fixed.stack]
    have ex269 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 269 m269) _ (.Regidx 5) (.Regidx 5) .ADDI (65536#64) 65
      (reg5 _ _ ((prepare_read (by decide)).trans p269_5)) (put5 _ _)
    let m270 := advanceRegister c.base 269 m269 .x5 (65601#64)
    obtain ⟨h269,l270⟩ := l269.writeReg (j:=270) e .x5 (65601#64) rfl (by decide) rfl ex269
    have r269 : Recorded c (event c.base 269) m269 m270 := h269.recorded rfl
    have p270_13 : m270.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m270,m269,m268,m267,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p270_5 : m270.regs.get? .x5 = some (65601#64) := by
      simp (disch := decide) only [m270,m269,m268,m267,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run270 := (stepBranch (j:=278) (k:=271) e l270 32
      (.Regidx 13) (.Regidx 5) .BGEU (c.a.q.event 0) (65601#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p270_13)) (reg5 _ _ ((prepare_read (by decide)).trans p270_5))).1
    have test270 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 0) (65601#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test270] at run270
    let m271 := proceed c.base 270 m270
    obtain ⟨h270,l271⟩ := l270.fall (j:=271) e rfl run270
    have r270 : Recorded c (event c.base 270) m270 m271 := h270.recorded rfl
    refine ⟨m271, (r267 (r268 (r269 (r270 (.done _))))), h.fixed.update l271.stable ?_ l271.loaded rfl, l271.pc, ?_⟩
    · simp (disch := decide) only [m271,m270,m269,m268,m267,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs215,m271,m270,m269,m268,m267,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock215 (e : Boundary c p s) : Advances c p s (.g215) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 271) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m271 := t
  have l271 : Live c p s m271 271 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 271 (some (c.a.input + word 56,8)), event c.base 272 none, event c.base 273 none, event c.base 274 none] u ∧ AtGate c p s x u (if c.a.q.event 56 ≥ 65536#64 then .bad else .g217)
  split
  · rename_i hb
    have p271_10 : m271.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m271,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok271 : c.access (c.a.input+56) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨56, _safe, by decide, rfl⟩))⟩)
    have value271 : loadWord p m271 (c.a.input+56) = c.a.q.event 56 := by
      exact h.fixed.inputs.owns215_215  _seen _safe
    let m272 := advanceRegister c.base 271 m271 .x15 (c.a.q.event 56)
    obtain ⟨h271,l272⟩ := l271.load (j:=272) (ptr:=c.a.input) (a:=c.a.input+56) (word:=c.a.q.event 56) e
      (.Regidx 10) (.Regidx 15) 56 .x15 id rfl ok271 (e.readAligned _ _ ok271) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p271_10)) value271 put15 rfl (by decide) rfl
    have r271 : Recorded c (event c.base 271 (some (c.a.input+56,8))) m271 m272 := by
      apply h271.recorded
      change event c.base 271 ((m271.regs.get? .x10).map fun a => (a+56#64,8)) = _
      rw [p271_10]; rfl
    have ex272 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 272 m272) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m273 := advanceRegister c.base 272 m272 .x5 (1#64)
    obtain ⟨h272,l273⟩ := l272.writeReg (j:=273) e .x5 (1#64) rfl (by decide) rfl ex272
    have r272 : Recorded c (event c.base 272) m272 m273 := h272.recorded rfl
    have p273_5 : m273.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m273,advance_known,advance_other,store_other,redirected,proceeded,m272,m271,rev,rsz,h.fixed.stack]
    have ex273 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 273 m273) _ (.Regidx 5) (.Regidx 5) .SLLI (1#64) 16
      (reg5 _ _ ((prepare_read (by decide)).trans p273_5)) (put5 _ _)
    let m274 := advanceRegister c.base 273 m273 .x5 (65536#64)
    obtain ⟨h273,l274⟩ := l273.writeReg (j:=274) e .x5 (65536#64) rfl (by decide) rfl ex273
    have r273 : Recorded c (event c.base 273) m273 m274 := h273.recorded rfl
    have p274_15 : m274.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m274,m273,m272,m271,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p274_5 : m274.regs.get? .x5 = some (65536#64) := by
      simp (disch := decide) only [m274,m273,m272,m271,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run274 := (stepBranch (j:=278) (k:=275) e l274 16
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 56) (65536#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p274_15)) (reg5 _ _ ((prepare_read (by decide)).trans p274_5))).1
    have test274 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 56) (65536#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test274] at run274
    let m278 := redirect c.base 274 278 m274
    obtain ⟨h274,l278⟩ := l274.taken (j:=278) e run274
    have r274 : Recorded c (event c.base 274) m274 m278 := h274.recorded rfl
    refine ⟨m278, (r271 (r272 (r273 (r274 (.done _))))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m274,m273,m272,m271,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m274,m273,m272,m271,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p271_10 : m271.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m271,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok271 : c.access (c.a.input+56) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨56, _safe, by decide, rfl⟩))⟩)
    have value271 : loadWord p m271 (c.a.input+56) = c.a.q.event 56 := by
      exact h.fixed.inputs.owns215_215  _seen _safe
    let m272 := advanceRegister c.base 271 m271 .x15 (c.a.q.event 56)
    obtain ⟨h271,l272⟩ := l271.load (j:=272) (ptr:=c.a.input) (a:=c.a.input+56) (word:=c.a.q.event 56) e
      (.Regidx 10) (.Regidx 15) 56 .x15 id rfl ok271 (e.readAligned _ _ ok271) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p271_10)) value271 put15 rfl (by decide) rfl
    have r271 : Recorded c (event c.base 271 (some (c.a.input+56,8))) m271 m272 := by
      apply h271.recorded
      change event c.base 271 ((m271.regs.get? .x10).map fun a => (a+56#64,8)) = _
      rw [p271_10]; rfl
    have ex272 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 272 m272) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m273 := advanceRegister c.base 272 m272 .x5 (1#64)
    obtain ⟨h272,l273⟩ := l272.writeReg (j:=273) e .x5 (1#64) rfl (by decide) rfl ex272
    have r272 : Recorded c (event c.base 272) m272 m273 := h272.recorded rfl
    have p273_5 : m273.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m273,advance_known,advance_other,store_other,redirected,proceeded,m272,m271,rev,rsz,h.fixed.stack]
    have ex273 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 273 m273) _ (.Regidx 5) (.Regidx 5) .SLLI (1#64) 16
      (reg5 _ _ ((prepare_read (by decide)).trans p273_5)) (put5 _ _)
    let m274 := advanceRegister c.base 273 m273 .x5 (65536#64)
    obtain ⟨h273,l274⟩ := l273.writeReg (j:=274) e .x5 (65536#64) rfl (by decide) rfl ex273
    have r273 : Recorded c (event c.base 273) m273 m274 := h273.recorded rfl
    have p274_15 : m274.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m274,m273,m272,m271,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p274_5 : m274.regs.get? .x5 = some (65536#64) := by
      simp (disch := decide) only [m274,m273,m272,m271,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run274 := (stepBranch (j:=278) (k:=275) e l274 16
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 56) (65536#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p274_15)) (reg5 _ _ ((prepare_read (by decide)).trans p274_5))).1
    have test274 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 56) (65536#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test274] at run274
    let m275 := proceed c.base 274 m274
    obtain ⟨h274,l275⟩ := l274.fall (j:=275) e rfl run274
    have r274 : Recorded c (event c.base 274) m274 m275 := h274.recorded rfl
    refine ⟨m275, (r271 (r272 (r273 (r274 (.done _))))), h.fixed.update l275.stable ?_ l275.loaded rfl, l275.pc, ?_⟩
    · simp (disch := decide) only [m275,m274,m273,m272,m271,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs217,m275,m274,m273,m272,m271,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock217 (e : Boundary c p s) : Advances c p s (.g217) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 275) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 56) := h.values
  rcases _regs with ⟨rev,rsz,rv⟩
  let m275 := t
  have l275 : Live c p s m275 275 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 275 none, event c.base 276 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 64#64) < c.a.q.event 56 then .bad else .g219)
  split
  · rename_i hb
    have p275_13 : m275.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m275,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack]
    have ex275 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 275 m275) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4032
      (reg13 _ _ ((prepare_read (by decide)).trans p275_13)) (put16 _ _)
    have sub275 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4032 = a - 64#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4032#12) = -64#64 from rfl)
    rw [sub275] at ex275
    let m276 := advanceRegister c.base 275 m275 .x16 ((c.a.q.event 0 - 64#64))
    obtain ⟨h275,l276⟩ := l275.writeReg (j:=276) e .x16 ((c.a.q.event 0 - 64#64)) rfl (by decide) rfl ex275
    have r275 : Recorded c (event c.base 275) m275 m276 := h275.recorded rfl
    have p276_16 : m276.regs.get? .x16 = some ((c.a.q.event 0 - 64#64)) := by
      simp (disch := decide) only [m276,m275,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p276_15 : m276.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m276,m275,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run276 := (stepBranch (j:=278) (k:=277) e l276 8
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 64#64)) (c.a.q.event 56) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p276_16)) (reg15 _ _ ((prepare_read (by decide)).trans p276_15))).1
    have test276 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 64#64)) (c.a.q.event 56) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test276] at run276
    let m278 := redirect c.base 276 278 m276
    obtain ⟨h276,l278⟩ := l276.taken (j:=278) e run276
    have r276 : Recorded c (event c.base 276) m276 m278 := h276.recorded rfl
    refine ⟨m278, (r275 (r276 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m276,m275,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m276,m275,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p275_13 : m275.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m275,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack]
    have ex275 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 275 m275) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4032
      (reg13 _ _ ((prepare_read (by decide)).trans p275_13)) (put16 _ _)
    have sub275 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4032 = a - 64#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4032#12) = -64#64 from rfl)
    rw [sub275] at ex275
    let m276 := advanceRegister c.base 275 m275 .x16 ((c.a.q.event 0 - 64#64))
    obtain ⟨h275,l276⟩ := l275.writeReg (j:=276) e .x16 ((c.a.q.event 0 - 64#64)) rfl (by decide) rfl ex275
    have r275 : Recorded c (event c.base 275) m275 m276 := h275.recorded rfl
    have p276_16 : m276.regs.get? .x16 = some ((c.a.q.event 0 - 64#64)) := by
      simp (disch := decide) only [m276,m275,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p276_15 : m276.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m276,m275,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run276 := (stepBranch (j:=278) (k:=277) e l276 8
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 64#64)) (c.a.q.event 56) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p276_16)) (reg15 _ _ ((prepare_read (by decide)).trans p276_15))).1
    have test276 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 64#64)) (c.a.q.event 56) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test276] at run276
    let m277 := proceed c.base 276 m276
    obtain ⟨h276,l277⟩ := l276.fall (j:=277) e rfl run276
    have r276 : Recorded c (event c.base 276) m276 m277 := h276.recorded rfl
    refine ⟨m277, (r275 (r276 (.done _))), h.fixed.update l277.stable ?_ l277.loaded rfl, l277.pc, ?_⟩
    · simp (disch := decide) only [m277,m276,m275,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs219,m277,m276,m275,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock219 (e : Boundary c p s) : Advances c p s (.g219) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 277) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) := h.values
  have rev := _regs
  let m277 := t
  have l277 : Live c p s m277 277 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 277 none] u ∧ AtGate c p s x u (.address)
  let m282 := redirect c.base 277 282 m277
  obtain ⟨h277,l282⟩ := stepJump (j:=282) e l277 20 rfl rfl
  have r277 : Recorded c (event c.base 277) m277 m282 := h277.recorded rfl
  refine ⟨m282, (r277 (.done _)), h.fixed.update l282.stable ?_ l282.loaded rfl, l282.pc, ?_⟩
  · simp (disch := decide) only [m282,m277,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
  simp (disch := decide) only [regs227,m282,m277,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
