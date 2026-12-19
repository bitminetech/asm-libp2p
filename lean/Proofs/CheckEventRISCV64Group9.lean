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

theorem advanceBlock163 (e : Boundary c p s) : Advances c p s (.g163) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 205) := h.pc
  have _regs : True := h.values
  let m205 := t
  have l205 : Live c p s m205 205 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 205 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 205 280 m205
  obtain ⟨h205,l280⟩ := stepJump (j:=280) e l205 300 rfl rfl
  have r205 : Recorded c (event c.base 205) m205 m280 := h205.recorded rfl
  refine ⟨m280, (r205 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m205,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m205,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock165 (e : Boundary c p s) : Advances c p s (.g165) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 206) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m206 := t
  have l206 : Live c p s m206 206 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 206 none, event c.base 207 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 21#64 then .g173 else .g166)
  split
  · rename_i hb
    have ex206 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 206 m206) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 21
      rfl (put5 _ _)
    let m207 := advanceRegister c.base 206 m206 .x5 (21#64)
    obtain ⟨h206,l207⟩ := l206.writeReg (j:=207) e .x5 (21#64) rfl (by decide) rfl ex206
    have r206 : Recorded c (event c.base 206) m206 m207 := h206.recorded rfl
    have p207_14 : m207.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m207,m206,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p207_5 : m207.regs.get? .x5 = some (21#64) := by
      simp (disch := decide) only [m207,m206,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run207 := (stepBranch (j:=216) (k:=208) e l207 36
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (21#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p207_14)) (reg5 _ _ ((prepare_read (by decide)).trans p207_5))).1
    have test207 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (21#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test207] at run207
    let m216 := redirect c.base 207 216 m207
    obtain ⟨h207,l216⟩ := l207.taken (j:=216) e run207
    have r207 : Recorded c (event c.base 207) m207 m216 := h207.recorded rfl
    refine ⟨m216, (r206 (r207 (.done _))), h.fixed.update l216.stable ?_ l216.loaded rfl, l216.pc, ?_⟩
    · simp (disch := decide) only [m216,m207,m206,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs173,m216,m207,m206,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex206 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 206 m206) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 21
      rfl (put5 _ _)
    let m207 := advanceRegister c.base 206 m206 .x5 (21#64)
    obtain ⟨h206,l207⟩ := l206.writeReg (j:=207) e .x5 (21#64) rfl (by decide) rfl ex206
    have r206 : Recorded c (event c.base 206) m206 m207 := h206.recorded rfl
    have p207_14 : m207.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m207,m206,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p207_5 : m207.regs.get? .x5 = some (21#64) := by
      simp (disch := decide) only [m207,m206,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run207 := (stepBranch (j:=216) (k:=208) e l207 36
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (21#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p207_14)) (reg5 _ _ ((prepare_read (by decide)).trans p207_5))).1
    have test207 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (21#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test207] at run207
    let m208 := proceed c.base 207 m207
    obtain ⟨h207,l208⟩ := l207.fall (j:=208) e rfl run207
    have r207 : Recorded c (event c.base 207) m207 m208 := h207.recorded rfl
    refine ⟨m208, (r206 (r207 (.done _))), h.fixed.update l208.stable ?_ l208.loaded rfl, l208.pc, ?_⟩
    · simp (disch := decide) only [m208,m207,m206,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs166,m208,m207,m206,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock166 (e : Boundary c p s) : Advances c p s (.g166) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 208) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m208 := t
  have l208 : Live c p s m208 208 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 208 (some (c.a.input + word 16,8)), event c.base 209 none, event c.base 210 none] u ∧ AtGate c p s x u (if c.a.q.event 16 < 1#64 then .bad else .g168)
  split
  · rename_i hb
    have p208_10 : m208.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m208,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok208 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value208 : loadWord p m208 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns166_166  _seen _safe
    let m209 := advanceRegister c.base 208 m208 .x15 (c.a.q.event 16)
    obtain ⟨h208,l209⟩ := l208.load (j:=209) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok208 (e.readAligned _ _ ok208) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p208_10)) value208 put15 rfl (by decide) rfl
    have r208 : Recorded c (event c.base 208 (some (c.a.input+16,8))) m208 m209 := by
      apply h208.recorded
      change event c.base 208 ((m208.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p208_10]; rfl
    have ex209 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 209 m209) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m210 := advanceRegister c.base 209 m209 .x5 (1#64)
    obtain ⟨h209,l210⟩ := l209.writeReg (j:=210) e .x5 (1#64) rfl (by decide) rfl ex209
    have r209 : Recorded c (event c.base 209) m209 m210 := h209.recorded rfl
    have p210_15 : m210.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m210,m209,m208,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p210_5 : m210.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m210,m209,m208,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run210 := (stepBranch (j:=278) (k:=211) e l210 272
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 16) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p210_15)) (reg5 _ _ ((prepare_read (by decide)).trans p210_5))).1
    have test210 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 16) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test210] at run210
    let m278 := redirect c.base 210 278 m210
    obtain ⟨h210,l278⟩ := l210.taken (j:=278) e run210
    have r210 : Recorded c (event c.base 210) m210 m278 := h210.recorded rfl
    refine ⟨m278, (r208 (r209 (r210 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m210,m209,m208,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m210,m209,m208,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p208_10 : m208.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m208,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok208 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value208 : loadWord p m208 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns166_166  _seen _safe
    let m209 := advanceRegister c.base 208 m208 .x15 (c.a.q.event 16)
    obtain ⟨h208,l209⟩ := l208.load (j:=209) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok208 (e.readAligned _ _ ok208) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p208_10)) value208 put15 rfl (by decide) rfl
    have r208 : Recorded c (event c.base 208 (some (c.a.input+16,8))) m208 m209 := by
      apply h208.recorded
      change event c.base 208 ((m208.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p208_10]; rfl
    have ex209 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 209 m209) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m210 := advanceRegister c.base 209 m209 .x5 (1#64)
    obtain ⟨h209,l210⟩ := l209.writeReg (j:=210) e .x5 (1#64) rfl (by decide) rfl ex209
    have r209 : Recorded c (event c.base 209) m209 m210 := h209.recorded rfl
    have p210_15 : m210.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m210,m209,m208,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p210_5 : m210.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m210,m209,m208,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run210 := (stepBranch (j:=278) (k:=211) e l210 272
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 16) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p210_15)) (reg5 _ _ ((prepare_read (by decide)).trans p210_5))).1
    have test210 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 16) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test210] at run210
    let m211 := proceed c.base 210 m210
    obtain ⟨h210,l211⟩ := l210.fall (j:=211) e rfl run210
    have r210 : Recorded c (event c.base 210) m210 m211 := h210.recorded rfl
    refine ⟨m211, (r208 (r209 (r210 (.done _)))), h.fixed.update l211.stable ?_ l211.loaded rfl, l211.pc, ?_⟩
    · simp (disch := decide) only [m211,m210,m209,m208,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs168,m211,m210,m209,m208,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock168 (e : Boundary c p s) : Advances c p s (.g168) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 211) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m211 := t
  have l211 : Live c p s m211 211 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 211 none, event c.base 212 none] u ∧ AtGate c p s x u (if c.a.q.event 16 ≥ 257#64 then .bad else .g169)
  split
  · rename_i hb
    have ex211 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 211 m211) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m212 := advanceRegister c.base 211 m211 .x5 (257#64)
    obtain ⟨h211,l212⟩ := l211.writeReg (j:=212) e .x5 (257#64) rfl (by decide) rfl ex211
    have r211 : Recorded c (event c.base 211) m211 m212 := h211.recorded rfl
    have p212_15 : m212.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m212,m211,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p212_5 : m212.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m212,m211,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run212 := (stepBranch (j:=278) (k:=213) e l212 264
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p212_15)) (reg5 _ _ ((prepare_read (by decide)).trans p212_5))).1
    have test212 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (257#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test212] at run212
    let m278 := redirect c.base 212 278 m212
    obtain ⟨h212,l278⟩ := l212.taken (j:=278) e run212
    have r212 : Recorded c (event c.base 212) m212 m278 := h212.recorded rfl
    refine ⟨m278, (r211 (r212 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m212,m211,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m212,m211,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex211 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 211 m211) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m212 := advanceRegister c.base 211 m211 .x5 (257#64)
    obtain ⟨h211,l212⟩ := l211.writeReg (j:=212) e .x5 (257#64) rfl (by decide) rfl ex211
    have r211 : Recorded c (event c.base 211) m211 m212 := h211.recorded rfl
    have p212_15 : m212.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m212,m211,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p212_5 : m212.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m212,m211,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run212 := (stepBranch (j:=278) (k:=213) e l212 264
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p212_15)) (reg5 _ _ ((prepare_read (by decide)).trans p212_5))).1
    have test212 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (257#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test212] at run212
    let m213 := proceed c.base 212 m212
    obtain ⟨h212,l213⟩ := l212.fall (j:=213) e rfl run212
    have r212 : Recorded c (event c.base 212) m212 m213 := h212.recorded rfl
    refine ⟨m213, (r211 (r212 (.done _))), h.fixed.update l213.stable ?_ l213.loaded rfl, l213.pc, ?_⟩
    · simp (disch := decide) only [m213,m212,m211,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs169,m213,m212,m211,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock169 (e : Boundary c p s) : Advances c p s (.g169) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 213) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m213 := t
  have l213 : Live c p s m213 213 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 213 none, event c.base 214 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 24#64) < c.a.q.event 16 then .bad else .g171)
  split
  · rename_i hb
    have p213_13 : m213.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m213,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex213 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 213 m213) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4072
      (reg13 _ _ ((prepare_read (by decide)).trans p213_13)) (put16 _ _)
    have sub213 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4072 = a - 24#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4072#12) = -24#64 from rfl)
    rw [sub213] at ex213
    let m214 := advanceRegister c.base 213 m213 .x16 ((c.a.q.event 0 - 24#64))
    obtain ⟨h213,l214⟩ := l213.writeReg (j:=214) e .x16 ((c.a.q.event 0 - 24#64)) rfl (by decide) rfl ex213
    have r213 : Recorded c (event c.base 213) m213 m214 := h213.recorded rfl
    have p214_16 : m214.regs.get? .x16 = some ((c.a.q.event 0 - 24#64)) := by
      simp (disch := decide) only [m214,m213,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p214_15 : m214.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m214,m213,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run214 := (stepBranch (j:=278) (k:=215) e l214 256
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p214_16)) (reg15 _ _ ((prepare_read (by decide)).trans p214_15))).1
    have test214 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test214] at run214
    let m278 := redirect c.base 214 278 m214
    obtain ⟨h214,l278⟩ := l214.taken (j:=278) e run214
    have r214 : Recorded c (event c.base 214) m214 m278 := h214.recorded rfl
    refine ⟨m278, (r213 (r214 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m214,m213,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m214,m213,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p213_13 : m213.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m213,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex213 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 213 m213) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4072
      (reg13 _ _ ((prepare_read (by decide)).trans p213_13)) (put16 _ _)
    have sub213 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4072 = a - 24#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4072#12) = -24#64 from rfl)
    rw [sub213] at ex213
    let m214 := advanceRegister c.base 213 m213 .x16 ((c.a.q.event 0 - 24#64))
    obtain ⟨h213,l214⟩ := l213.writeReg (j:=214) e .x16 ((c.a.q.event 0 - 24#64)) rfl (by decide) rfl ex213
    have r213 : Recorded c (event c.base 213) m213 m214 := h213.recorded rfl
    have p214_16 : m214.regs.get? .x16 = some ((c.a.q.event 0 - 24#64)) := by
      simp (disch := decide) only [m214,m213,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p214_15 : m214.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m214,m213,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run214 := (stepBranch (j:=278) (k:=215) e l214 256
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p214_16)) (reg15 _ _ ((prepare_read (by decide)).trans p214_15))).1
    have test214 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test214] at run214
    let m215 := proceed c.base 214 m214
    obtain ⟨h214,l215⟩ := l214.fall (j:=215) e rfl run214
    have r214 : Recorded c (event c.base 214) m214 m215 := h214.recorded rfl
    refine ⟨m215, (r213 (r214 (.done _))), h.fixed.update l215.stable ?_ l215.loaded rfl, l215.pc, ?_⟩
    · simp (disch := decide) only [m215,m214,m213,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs171,m215,m214,m213,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock171 (e : Boundary c p s) : Advances c p s (.g171) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 215) := h.pc
  have _regs : True := h.values
  let m215 := t
  have l215 : Live c p s m215 215 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 215 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 215 280 m215
  obtain ⟨h215,l280⟩ := stepJump (j:=280) e l215 260 rfl rfl
  have r215 : Recorded c (event c.base 215) m215 m280 := h215.recorded rfl
  refine ⟨m280, (r215 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m215,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m215,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock173 (e : Boundary c p s) : Advances c p s (.g173) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 216) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m216 := t
  have l216 : Live c p s m216 216 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 216 none, event c.base 217 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 22#64 then .g198 else .g174)
  split
  · rename_i hb
    have ex216 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 216 m216) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 22
      rfl (put5 _ _)
    let m217 := advanceRegister c.base 216 m216 .x5 (22#64)
    obtain ⟨h216,l217⟩ := l216.writeReg (j:=217) e .x5 (22#64) rfl (by decide) rfl ex216
    have r216 : Recorded c (event c.base 216) m216 m217 := h216.recorded rfl
    have p217_14 : m217.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m217,m216,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p217_5 : m217.regs.get? .x5 = some (22#64) := by
      simp (disch := decide) only [m217,m216,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run217 := (stepBranch (j:=244) (k:=218) e l217 108
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (22#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p217_14)) (reg5 _ _ ((prepare_read (by decide)).trans p217_5))).1
    have test217 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (22#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test217] at run217
    let m244 := redirect c.base 217 244 m217
    obtain ⟨h217,l244⟩ := l217.taken (j:=244) e run217
    have r217 : Recorded c (event c.base 217) m217 m244 := h217.recorded rfl
    refine ⟨m244, (r216 (r217 (.done _))), h.fixed.update l244.stable ?_ l244.loaded rfl, l244.pc, ?_⟩
    · simp (disch := decide) only [m244,m217,m216,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs198,m244,m217,m216,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex216 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 216 m216) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 22
      rfl (put5 _ _)
    let m217 := advanceRegister c.base 216 m216 .x5 (22#64)
    obtain ⟨h216,l217⟩ := l216.writeReg (j:=217) e .x5 (22#64) rfl (by decide) rfl ex216
    have r216 : Recorded c (event c.base 216) m216 m217 := h216.recorded rfl
    have p217_14 : m217.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m217,m216,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p217_5 : m217.regs.get? .x5 = some (22#64) := by
      simp (disch := decide) only [m217,m216,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run217 := (stepBranch (j:=244) (k:=218) e l217 108
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (22#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p217_14)) (reg5 _ _ ((prepare_read (by decide)).trans p217_5))).1
    have test217 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (22#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test217] at run217
    let m218 := proceed c.base 217 m217
    obtain ⟨h217,l218⟩ := l217.fall (j:=218) e rfl run217
    have r217 : Recorded c (event c.base 217) m217 m218 := h217.recorded rfl
    refine ⟨m218, (r216 (r217 (.done _))), h.fixed.update l218.stable ?_ l218.loaded rfl, l218.pc, ?_⟩
    · simp (disch := decide) only [m218,m217,m216,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs174,m218,m217,m216,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock174 (e : Boundary c p s) : Advances c p s (.g174) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 218) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m218 := t
  have l218 : Live c p s m218 218 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 218 none, event c.base 219 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 56#64 then .bad else .g175)
  split
  · rename_i hb
    have ex218 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 218 m218) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 56
      rfl (put5 _ _)
    let m219 := advanceRegister c.base 218 m218 .x5 (56#64)
    obtain ⟨h218,l219⟩ := l218.writeReg (j:=219) e .x5 (56#64) rfl (by decide) rfl ex218
    have r218 : Recorded c (event c.base 218) m218 m219 := h218.recorded rfl
    have p219_13 : m219.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m219,m218,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p219_5 : m219.regs.get? .x5 = some (56#64) := by
      simp (disch := decide) only [m219,m218,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run219 := (stepBranch (j:=278) (k:=220) e l219 236
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (56#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p219_13)) (reg5 _ _ ((prepare_read (by decide)).trans p219_5))).1
    have test219 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (56#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test219] at run219
    let m278 := redirect c.base 219 278 m219
    obtain ⟨h219,l278⟩ := l219.taken (j:=278) e run219
    have r219 : Recorded c (event c.base 219) m219 m278 := h219.recorded rfl
    refine ⟨m278, (r218 (r219 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m219,m218,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m219,m218,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex218 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 218 m218) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 56
      rfl (put5 _ _)
    let m219 := advanceRegister c.base 218 m218 .x5 (56#64)
    obtain ⟨h218,l219⟩ := l218.writeReg (j:=219) e .x5 (56#64) rfl (by decide) rfl ex218
    have r218 : Recorded c (event c.base 218) m218 m219 := h218.recorded rfl
    have p219_13 : m219.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m219,m218,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p219_5 : m219.regs.get? .x5 = some (56#64) := by
      simp (disch := decide) only [m219,m218,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run219 := (stepBranch (j:=278) (k:=220) e l219 236
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (56#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p219_13)) (reg5 _ _ ((prepare_read (by decide)).trans p219_5))).1
    have test219 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (56#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test219] at run219
    let m220 := proceed c.base 219 m219
    obtain ⟨h219,l220⟩ := l219.fall (j:=220) e rfl run219
    have r219 : Recorded c (event c.base 219) m219 m220 := h219.recorded rfl
    refine ⟨m220, (r218 (r219 (.done _))), h.fixed.update l220.stable ?_ l220.loaded rfl, l220.pc, ?_⟩
    · simp (disch := decide) only [m220,m219,m218,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs175,m220,m219,m218,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock175 (e : Boundary c p s) : Advances c p s (.g175) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 220) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m220 := t
  have l220 : Live c p s m220 220 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 220 (some (c.a.input + word 24,8)), event c.base 221 none, event c.base 222 none] u ∧ AtGate c p s x u (if c.a.q.event 24 < 1#64 then .bad else .g177)
  split
  · rename_i hb
    have p220_10 : m220.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m220,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok220 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value220 : loadWord p m220 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns175_175  _seen _safe
    let m221 := advanceRegister c.base 220 m220 .x15 (c.a.q.event 24)
    obtain ⟨h220,l221⟩ := l220.load (j:=221) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok220 (e.readAligned _ _ ok220) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p220_10)) value220 put15 rfl (by decide) rfl
    have r220 : Recorded c (event c.base 220 (some (c.a.input+24,8))) m220 m221 := by
      apply h220.recorded
      change event c.base 220 ((m220.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p220_10]; rfl
    have ex221 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 221 m221) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m222 := advanceRegister c.base 221 m221 .x5 (1#64)
    obtain ⟨h221,l222⟩ := l221.writeReg (j:=222) e .x5 (1#64) rfl (by decide) rfl ex221
    have r221 : Recorded c (event c.base 221) m221 m222 := h221.recorded rfl
    have p222_15 : m222.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m222,m221,m220,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p222_5 : m222.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m222,m221,m220,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run222 := (stepBranch (j:=278) (k:=223) e l222 224
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 24) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p222_15)) (reg5 _ _ ((prepare_read (by decide)).trans p222_5))).1
    have test222 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 24) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test222] at run222
    let m278 := redirect c.base 222 278 m222
    obtain ⟨h222,l278⟩ := l222.taken (j:=278) e run222
    have r222 : Recorded c (event c.base 222) m222 m278 := h222.recorded rfl
    refine ⟨m278, (r220 (r221 (r222 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m222,m221,m220,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m222,m221,m220,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p220_10 : m220.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m220,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok220 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value220 : loadWord p m220 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns175_175  _seen _safe
    let m221 := advanceRegister c.base 220 m220 .x15 (c.a.q.event 24)
    obtain ⟨h220,l221⟩ := l220.load (j:=221) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok220 (e.readAligned _ _ ok220) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p220_10)) value220 put15 rfl (by decide) rfl
    have r220 : Recorded c (event c.base 220 (some (c.a.input+24,8))) m220 m221 := by
      apply h220.recorded
      change event c.base 220 ((m220.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p220_10]; rfl
    have ex221 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 221 m221) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m222 := advanceRegister c.base 221 m221 .x5 (1#64)
    obtain ⟨h221,l222⟩ := l221.writeReg (j:=222) e .x5 (1#64) rfl (by decide) rfl ex221
    have r221 : Recorded c (event c.base 221) m221 m222 := h221.recorded rfl
    have p222_15 : m222.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m222,m221,m220,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p222_5 : m222.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m222,m221,m220,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run222 := (stepBranch (j:=278) (k:=223) e l222 224
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 24) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p222_15)) (reg5 _ _ ((prepare_read (by decide)).trans p222_5))).1
    have test222 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 24) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test222] at run222
    let m223 := proceed c.base 222 m222
    obtain ⟨h222,l223⟩ := l222.fall (j:=223) e rfl run222
    have r222 : Recorded c (event c.base 222) m222 m223 := h222.recorded rfl
    refine ⟨m223, (r220 (r221 (r222 (.done _)))), h.fixed.update l223.stable ?_ l223.loaded rfl, l223.pc, ?_⟩
    · simp (disch := decide) only [m223,m222,m221,m220,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs177,m223,m222,m221,m220,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock177 (e : Boundary c p s) : Advances c p s (.g177) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 223) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rv⟩
  let m223 := t
  have l223 : Live c p s m223 223 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 223 none, event c.base 224 none] u ∧ AtGate c p s x u (if c.a.q.event 24 ≥ 257#64 then .bad else .g178)
  split
  · rename_i hb
    have ex223 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 223 m223) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m224 := advanceRegister c.base 223 m223 .x5 (257#64)
    obtain ⟨h223,l224⟩ := l223.writeReg (j:=224) e .x5 (257#64) rfl (by decide) rfl ex223
    have r223 : Recorded c (event c.base 223) m223 m224 := h223.recorded rfl
    have p224_15 : m224.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m224,m223,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p224_5 : m224.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m224,m223,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run224 := (stepBranch (j:=278) (k:=225) e l224 216
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p224_15)) (reg5 _ _ ((prepare_read (by decide)).trans p224_5))).1
    have test224 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (257#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test224] at run224
    let m278 := redirect c.base 224 278 m224
    obtain ⟨h224,l278⟩ := l224.taken (j:=278) e run224
    have r224 : Recorded c (event c.base 224) m224 m278 := h224.recorded rfl
    refine ⟨m278, (r223 (r224 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m224,m223,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m224,m223,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex223 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 223 m223) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m224 := advanceRegister c.base 223 m223 .x5 (257#64)
    obtain ⟨h223,l224⟩ := l223.writeReg (j:=224) e .x5 (257#64) rfl (by decide) rfl ex223
    have r223 : Recorded c (event c.base 223) m223 m224 := h223.recorded rfl
    have p224_15 : m224.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m224,m223,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p224_5 : m224.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m224,m223,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run224 := (stepBranch (j:=278) (k:=225) e l224 216
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p224_15)) (reg5 _ _ ((prepare_read (by decide)).trans p224_5))).1
    have test224 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (257#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test224] at run224
    let m225 := proceed c.base 224 m224
    obtain ⟨h224,l225⟩ := l224.fall (j:=225) e rfl run224
    have r224 : Recorded c (event c.base 224) m224 m225 := h224.recorded rfl
    refine ⟨m225, (r223 (r224 (.done _))), h.fixed.update l225.stable ?_ l225.loaded rfl, l225.pc, ?_⟩
    · simp (disch := decide) only [m225,m224,m223,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs178,m225,m224,m223,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock178 (e : Boundary c p s) : Advances c p s (.g178) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 225) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rv⟩
  let m225 := t
  have l225 : Live c p s m225 225 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 225 none, event c.base 226 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 56#64) < c.a.q.event 24 then .bad else .g180)
  split
  · rename_i hb
    have p225_13 : m225.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m225,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    have ex225 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 225 m225) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4040
      (reg13 _ _ ((prepare_read (by decide)).trans p225_13)) (put16 _ _)
    have sub225 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4040 = a - 56#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4040#12) = -56#64 from rfl)
    rw [sub225] at ex225
    let m226 := advanceRegister c.base 225 m225 .x16 ((c.a.q.event 0 - 56#64))
    obtain ⟨h225,l226⟩ := l225.writeReg (j:=226) e .x16 ((c.a.q.event 0 - 56#64)) rfl (by decide) rfl ex225
    have r225 : Recorded c (event c.base 225) m225 m226 := h225.recorded rfl
    have p226_16 : m226.regs.get? .x16 = some ((c.a.q.event 0 - 56#64)) := by
      simp (disch := decide) only [m226,m225,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p226_15 : m226.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m226,m225,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run226 := (stepBranch (j:=278) (k:=227) e l226 208
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 56#64)) (c.a.q.event 24) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p226_16)) (reg15 _ _ ((prepare_read (by decide)).trans p226_15))).1
    have test226 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 56#64)) (c.a.q.event 24) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test226] at run226
    let m278 := redirect c.base 226 278 m226
    obtain ⟨h226,l278⟩ := l226.taken (j:=278) e run226
    have r226 : Recorded c (event c.base 226) m226 m278 := h226.recorded rfl
    refine ⟨m278, (r225 (r226 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m226,m225,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m226,m225,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p225_13 : m225.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m225,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    have ex225 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 225 m225) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4040
      (reg13 _ _ ((prepare_read (by decide)).trans p225_13)) (put16 _ _)
    have sub225 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4040 = a - 56#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4040#12) = -56#64 from rfl)
    rw [sub225] at ex225
    let m226 := advanceRegister c.base 225 m225 .x16 ((c.a.q.event 0 - 56#64))
    obtain ⟨h225,l226⟩ := l225.writeReg (j:=226) e .x16 ((c.a.q.event 0 - 56#64)) rfl (by decide) rfl ex225
    have r225 : Recorded c (event c.base 225) m225 m226 := h225.recorded rfl
    have p226_16 : m226.regs.get? .x16 = some ((c.a.q.event 0 - 56#64)) := by
      simp (disch := decide) only [m226,m225,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p226_15 : m226.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m226,m225,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run226 := (stepBranch (j:=278) (k:=227) e l226 208
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 56#64)) (c.a.q.event 24) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p226_16)) (reg15 _ _ ((prepare_read (by decide)).trans p226_15))).1
    have test226 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 56#64)) (c.a.q.event 24) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test226] at run226
    let m227 := proceed c.base 226 m226
    obtain ⟨h226,l227⟩ := l226.fall (j:=227) e rfl run226
    have r226 : Recorded c (event c.base 226) m226 m227 := h226.recorded rfl
    refine ⟨m227, (r225 (r226 (.done _))), h.fixed.update l227.stable ?_ l227.loaded rfl, l227.pc, ?_⟩
    · simp (disch := decide) only [m227,m226,m225,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs180,m227,m226,m225,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
