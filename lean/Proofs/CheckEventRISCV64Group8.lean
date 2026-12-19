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

theorem advanceBlock145 (e : Boundary c p s) : Advances c p s (.g145) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 183) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m183 := t
  have l183 : Live c p s m183 183 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 183 none, event c.base 184 none] u ∧ AtGate c p s x u (if c.a.q.event 16 ≥ 257#64 then .bad else .g146)
  split
  · rename_i hb
    have ex183 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 183 m183) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m184 := advanceRegister c.base 183 m183 .x5 (257#64)
    obtain ⟨h183,l184⟩ := l183.writeReg (j:=184) e .x5 (257#64) rfl (by decide) rfl ex183
    have r183 : Recorded c (event c.base 183) m183 m184 := h183.recorded rfl
    have p184_15 : m184.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m184,m183,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p184_5 : m184.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m184,m183,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run184 := (stepBranch (j:=278) (k:=185) e l184 376
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p184_15)) (reg5 _ _ ((prepare_read (by decide)).trans p184_5))).1
    have test184 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (257#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test184] at run184
    let m278 := redirect c.base 184 278 m184
    obtain ⟨h184,l278⟩ := l184.taken (j:=278) e run184
    have r184 : Recorded c (event c.base 184) m184 m278 := h184.recorded rfl
    refine ⟨m278, (r183 (r184 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex183 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 183 m183) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m184 := advanceRegister c.base 183 m183 .x5 (257#64)
    obtain ⟨h183,l184⟩ := l183.writeReg (j:=184) e .x5 (257#64) rfl (by decide) rfl ex183
    have r183 : Recorded c (event c.base 183) m183 m184 := h183.recorded rfl
    have p184_15 : m184.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m184,m183,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p184_5 : m184.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m184,m183,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run184 := (stepBranch (j:=278) (k:=185) e l184 376
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p184_15)) (reg5 _ _ ((prepare_read (by decide)).trans p184_5))).1
    have test184 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (257#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test184] at run184
    let m185 := proceed c.base 184 m184
    obtain ⟨h184,l185⟩ := l184.fall (j:=185) e rfl run184
    have r184 : Recorded c (event c.base 184) m184 m185 := h184.recorded rfl
    refine ⟨m185, (r183 (r184 (.done _))), h.fixed.update l185.stable ?_ l185.loaded rfl, l185.pc, ?_⟩
    · simp (disch := decide) only [m185,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs146,m185,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock146 (e : Boundary c p s) : Advances c p s (.g146) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 185) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m185 := t
  have l185 : Live c p s m185 185 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 185 none, event c.base 186 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 160#64) < c.a.q.event 16 then .bad else .g148)
  split
  · rename_i hb
    have p185_13 : m185.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m185,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex185 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 185 m185) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 3936
      (reg13 _ _ ((prepare_read (by decide)).trans p185_13)) (put16 _ _)
    have sub185 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 3936 = a - 160#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (3936#12) = -160#64 from rfl)
    rw [sub185] at ex185
    let m186 := advanceRegister c.base 185 m185 .x16 ((c.a.q.event 0 - 160#64))
    obtain ⟨h185,l186⟩ := l185.writeReg (j:=186) e .x16 ((c.a.q.event 0 - 160#64)) rfl (by decide) rfl ex185
    have r185 : Recorded c (event c.base 185) m185 m186 := h185.recorded rfl
    have p186_16 : m186.regs.get? .x16 = some ((c.a.q.event 0 - 160#64)) := by
      simp (disch := decide) only [m186,m185,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p186_15 : m186.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m186,m185,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run186 := (stepBranch (j:=278) (k:=187) e l186 368
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 160#64)) (c.a.q.event 16) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p186_16)) (reg15 _ _ ((prepare_read (by decide)).trans p186_15))).1
    have test186 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 160#64)) (c.a.q.event 16) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test186] at run186
    let m278 := redirect c.base 186 278 m186
    obtain ⟨h186,l278⟩ := l186.taken (j:=278) e run186
    have r186 : Recorded c (event c.base 186) m186 m278 := h186.recorded rfl
    refine ⟨m278, (r185 (r186 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m186,m185,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m186,m185,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p185_13 : m185.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m185,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex185 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 185 m185) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 3936
      (reg13 _ _ ((prepare_read (by decide)).trans p185_13)) (put16 _ _)
    have sub185 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 3936 = a - 160#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (3936#12) = -160#64 from rfl)
    rw [sub185] at ex185
    let m186 := advanceRegister c.base 185 m185 .x16 ((c.a.q.event 0 - 160#64))
    obtain ⟨h185,l186⟩ := l185.writeReg (j:=186) e .x16 ((c.a.q.event 0 - 160#64)) rfl (by decide) rfl ex185
    have r185 : Recorded c (event c.base 185) m185 m186 := h185.recorded rfl
    have p186_16 : m186.regs.get? .x16 = some ((c.a.q.event 0 - 160#64)) := by
      simp (disch := decide) only [m186,m185,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p186_15 : m186.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m186,m185,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run186 := (stepBranch (j:=278) (k:=187) e l186 368
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 160#64)) (c.a.q.event 16) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p186_16)) (reg15 _ _ ((prepare_read (by decide)).trans p186_15))).1
    have test186 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 160#64)) (c.a.q.event 16) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test186] at run186
    let m187 := proceed c.base 186 m186
    obtain ⟨h186,l187⟩ := l186.fall (j:=187) e rfl run186
    have r186 : Recorded c (event c.base 186) m186 m187 := h186.recorded rfl
    refine ⟨m187, (r185 (r186 (.done _))), h.fixed.update l187.stable ?_ l187.loaded rfl, l187.pc, ?_⟩
    · simp (disch := decide) only [m187,m186,m185,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs148,m187,m186,m185,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock148 (e : Boundary c p s) : Advances c p s (.g148) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 187) := h.pc
  have _regs : True := h.values
  let m187 := t
  have l187 : Live c p s m187 187 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 187 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 187 280 m187
  obtain ⟨h187,l280⟩ := stepJump (j:=280) e l187 372 rfl rfl
  have r187 : Recorded c (event c.base 187) m187 m280 := h187.recorded rfl
  refine ⟨m280, (r187 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m187,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m187,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock150 (e : Boundary c p s) : Advances c p s (.g150) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 188) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m188 := t
  have l188 : Live c p s m188 188 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 188 none, event c.base 189 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 20#64 then .g165 else .g151)
  split
  · rename_i hb
    have ex188 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 188 m188) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 20
      rfl (put5 _ _)
    let m189 := advanceRegister c.base 188 m188 .x5 (20#64)
    obtain ⟨h188,l189⟩ := l188.writeReg (j:=189) e .x5 (20#64) rfl (by decide) rfl ex188
    have r188 : Recorded c (event c.base 188) m188 m189 := h188.recorded rfl
    have p189_14 : m189.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m189,m188,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p189_5 : m189.regs.get? .x5 = some (20#64) := by
      simp (disch := decide) only [m189,m188,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run189 := (stepBranch (j:=206) (k:=190) e l189 68
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (20#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p189_14)) (reg5 _ _ ((prepare_read (by decide)).trans p189_5))).1
    have test189 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (20#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test189] at run189
    let m206 := redirect c.base 189 206 m189
    obtain ⟨h189,l206⟩ := l189.taken (j:=206) e run189
    have r189 : Recorded c (event c.base 189) m189 m206 := h189.recorded rfl
    refine ⟨m206, (r188 (r189 (.done _))), h.fixed.update l206.stable ?_ l206.loaded rfl, l206.pc, ?_⟩
    · simp (disch := decide) only [m206,m189,m188,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs165,m206,m189,m188,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex188 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 188 m188) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 20
      rfl (put5 _ _)
    let m189 := advanceRegister c.base 188 m188 .x5 (20#64)
    obtain ⟨h188,l189⟩ := l188.writeReg (j:=189) e .x5 (20#64) rfl (by decide) rfl ex188
    have r188 : Recorded c (event c.base 188) m188 m189 := h188.recorded rfl
    have p189_14 : m189.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m189,m188,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p189_5 : m189.regs.get? .x5 = some (20#64) := by
      simp (disch := decide) only [m189,m188,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run189 := (stepBranch (j:=206) (k:=190) e l189 68
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (20#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p189_14)) (reg5 _ _ ((prepare_read (by decide)).trans p189_5))).1
    have test189 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (20#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test189] at run189
    let m190 := proceed c.base 189 m189
    obtain ⟨h189,l190⟩ := l189.fall (j:=190) e rfl run189
    have r189 : Recorded c (event c.base 189) m189 m190 := h189.recorded rfl
    refine ⟨m190, (r188 (r189 (.done _))), h.fixed.update l190.stable ?_ l190.loaded rfl, l190.pc, ?_⟩
    · simp (disch := decide) only [m190,m189,m188,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs151,m190,m189,m188,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock151 (e : Boundary c p s) : Advances c p s (.g151) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 190) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m190 := t
  have l190 : Live c p s m190 190 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 190 none, event c.base 191 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 32#64 then .bad else .g152)
  split
  · rename_i hb
    have ex190 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 190 m190) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m191 := advanceRegister c.base 190 m190 .x5 (32#64)
    obtain ⟨h190,l191⟩ := l190.writeReg (j:=191) e .x5 (32#64) rfl (by decide) rfl ex190
    have r190 : Recorded c (event c.base 190) m190 m191 := h190.recorded rfl
    have p191_13 : m191.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m191,m190,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p191_5 : m191.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m191,m190,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run191 := (stepBranch (j:=278) (k:=192) e l191 348
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p191_13)) (reg5 _ _ ((prepare_read (by decide)).trans p191_5))).1
    have test191 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test191] at run191
    let m278 := redirect c.base 191 278 m191
    obtain ⟨h191,l278⟩ := l191.taken (j:=278) e run191
    have r191 : Recorded c (event c.base 191) m191 m278 := h191.recorded rfl
    refine ⟨m278, (r190 (r191 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex190 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 190 m190) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m191 := advanceRegister c.base 190 m190 .x5 (32#64)
    obtain ⟨h190,l191⟩ := l190.writeReg (j:=191) e .x5 (32#64) rfl (by decide) rfl ex190
    have r190 : Recorded c (event c.base 190) m190 m191 := h190.recorded rfl
    have p191_13 : m191.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m191,m190,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p191_5 : m191.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m191,m190,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run191 := (stepBranch (j:=278) (k:=192) e l191 348
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p191_13)) (reg5 _ _ ((prepare_read (by decide)).trans p191_5))).1
    have test191 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test191] at run191
    let m192 := proceed c.base 191 m191
    obtain ⟨h191,l192⟩ := l191.fall (j:=192) e rfl run191
    have r191 : Recorded c (event c.base 191) m191 m192 := h191.recorded rfl
    refine ⟨m192, (r190 (r191 (.done _))), h.fixed.update l192.stable ?_ l192.loaded rfl, l192.pc, ?_⟩
    · simp (disch := decide) only [m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs152,m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock152 (e : Boundary c p s) : Advances c p s (.g152) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 192) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m192 := t
  have l192 : Live c p s m192 192 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 192 (some (c.a.input + word 16,8)), event c.base 193 none, event c.base 194 none] u ∧ AtGate c p s x u (if c.a.q.event 16 ≥ 4#64 then .bad else .g154)
  split
  · rename_i hb
    have p192_10 : m192.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m192,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok192 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value192 : loadWord p m192 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns152_152  _seen _safe
    let m193 := advanceRegister c.base 192 m192 .x15 (c.a.q.event 16)
    obtain ⟨h192,l193⟩ := l192.load (j:=193) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok192 (e.readAligned _ _ ok192) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p192_10)) value192 put15 rfl (by decide) rfl
    have r192 : Recorded c (event c.base 192 (some (c.a.input+16,8))) m192 m193 := by
      apply h192.recorded
      change event c.base 192 ((m192.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p192_10]; rfl
    have ex193 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 193 m193) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
      rfl (put5 _ _)
    let m194 := advanceRegister c.base 193 m193 .x5 (4#64)
    obtain ⟨h193,l194⟩ := l193.writeReg (j:=194) e .x5 (4#64) rfl (by decide) rfl ex193
    have r193 : Recorded c (event c.base 193) m193 m194 := h193.recorded rfl
    have p194_15 : m194.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m194,m193,m192,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p194_5 : m194.regs.get? .x5 = some (4#64) := by
      simp (disch := decide) only [m194,m193,m192,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run194 := (stepBranch (j:=278) (k:=195) e l194 336
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (4#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p194_15)) (reg5 _ _ ((prepare_read (by decide)).trans p194_5))).1
    have test194 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (4#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test194] at run194
    let m278 := redirect c.base 194 278 m194
    obtain ⟨h194,l278⟩ := l194.taken (j:=278) e run194
    have r194 : Recorded c (event c.base 194) m194 m278 := h194.recorded rfl
    refine ⟨m278, (r192 (r193 (r194 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m194,m193,m192,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m194,m193,m192,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p192_10 : m192.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m192,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok192 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value192 : loadWord p m192 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns152_152  _seen _safe
    let m193 := advanceRegister c.base 192 m192 .x15 (c.a.q.event 16)
    obtain ⟨h192,l193⟩ := l192.load (j:=193) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok192 (e.readAligned _ _ ok192) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p192_10)) value192 put15 rfl (by decide) rfl
    have r192 : Recorded c (event c.base 192 (some (c.a.input+16,8))) m192 m193 := by
      apply h192.recorded
      change event c.base 192 ((m192.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p192_10]; rfl
    have ex193 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 193 m193) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
      rfl (put5 _ _)
    let m194 := advanceRegister c.base 193 m193 .x5 (4#64)
    obtain ⟨h193,l194⟩ := l193.writeReg (j:=194) e .x5 (4#64) rfl (by decide) rfl ex193
    have r193 : Recorded c (event c.base 193) m193 m194 := h193.recorded rfl
    have p194_15 : m194.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m194,m193,m192,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p194_5 : m194.regs.get? .x5 = some (4#64) := by
      simp (disch := decide) only [m194,m193,m192,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run194 := (stepBranch (j:=278) (k:=195) e l194 336
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (4#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p194_15)) (reg5 _ _ ((prepare_read (by decide)).trans p194_5))).1
    have test194 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (4#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test194] at run194
    let m195 := proceed c.base 194 m194
    obtain ⟨h194,l195⟩ := l194.fall (j:=195) e rfl run194
    have r194 : Recorded c (event c.base 194) m194 m195 := h194.recorded rfl
    refine ⟨m195, (r192 (r193 (r194 (.done _)))), h.fixed.update l195.stable ?_ l195.loaded rfl, l195.pc, ?_⟩
    · simp (disch := decide) only [m195,m194,m193,m192,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs154,m195,m194,m193,m192,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock154 (e : Boundary c p s) : Advances c p s (.g154) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 195) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rv⟩
  let m195 := t
  have l195 : Live c p s m195 195 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 195 none] u ∧ AtGate c p s x u (if c.a.q.event 16 = 0#64 then .g158 else .g155)
  split
  · rename_i hb
    have p195_15 : m195.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m195,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run195 := (stepBranch (j:=198) (k:=196) e l195 12
      (.Regidx 15) (.Regidx 0) .BEQ (c.a.q.event 16) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p195_15)) rfl).1
    have test195 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.a.q.event 16) (0#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test195] at run195
    let m198 := redirect c.base 195 198 m195
    obtain ⟨h195,l198⟩ := l195.taken (j:=198) e run195
    have r195 : Recorded c (event c.base 195) m195 m198 := h195.recorded rfl
    refine ⟨m198, (r195 (.done _)), h.fixed.update l198.stable ?_ l198.loaded rfl, l198.pc, ?_⟩
    · simp (disch := decide) only [m198,m195,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs158,m198,m195,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p195_15 : m195.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m195,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run195 := (stepBranch (j:=198) (k:=196) e l195 12
      (.Regidx 15) (.Regidx 0) .BEQ (c.a.q.event 16) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p195_15)) rfl).1
    have test195 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.a.q.event 16) (0#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test195] at run195
    let m196 := proceed c.base 195 m195
    obtain ⟨h195,l196⟩ := l195.fall (j:=196) e rfl run195
    have r195 : Recorded c (event c.base 195) m195 m196 := h195.recorded rfl
    refine ⟨m196, (r195 (.done _)), h.fixed.update l196.stable ?_ l196.loaded rfl, l196.pc, ?_⟩
    · simp (disch := decide) only [m196,m195,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs155,m196,m195,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock155 (e : Boundary c p s) : Advances c p s (.g155) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 196) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m196 := t
  have l196 : Live c p s m196 196 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 196 (some (c.a.state + word 1216,8)), event c.base 197 none] u ∧ AtGate c p s x u (if c.a.q.state 1216 = 0#64 then .bad else .g158)
  split
  · rename_i hb
    have p196_12 : m196.regs.get? .x12 = some (c.a.state) := by
      simp (disch := decide) only [m196,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok196 : c.access (c.a.state+1216) 8 := (.inl ⟨rfl, .inr (.inr (.inr ⟨1216, by decide, by decide, rfl⟩))⟩)
    have value196 : loadWord p m196 (c.a.state+1216) = c.a.q.state 1216 := by
      exact h.fixed.inputs.owns155_155  _seen _safe
    let m197 := advanceRegister c.base 196 m196 .x15 (c.a.q.state 1216)
    obtain ⟨h196,l197⟩ := l196.load (j:=197) (ptr:=c.a.state) (a:=c.a.state+1216) (word:=c.a.q.state 1216) e
      (.Regidx 12) (.Regidx 15) 1216 .x15 id rfl ok196 (e.readAligned _ _ ok196) rfl
      (reg12 _ _ ((prepare_read (by decide)).trans p196_12)) value196 put15 rfl (by decide) rfl
    have r196 : Recorded c (event c.base 196 (some (c.a.state+1216,8))) m196 m197 := by
      apply h196.recorded
      change event c.base 196 ((m196.regs.get? .x12).map fun a => (a+1216#64,8)) = _
      rw [p196_12]; rfl
    have p197_15 : m197.regs.get? .x15 = some (c.a.q.state 1216) := by
      simp (disch := decide) only [m197,m196,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run197 := (stepBranch (j:=278) (k:=198) e l197 324
      (.Regidx 15) (.Regidx 0) .BEQ (c.a.q.state 1216) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p197_15)) rfl).1
    have test197 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.a.q.state 1216) (0#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test197] at run197
    let m278 := redirect c.base 197 278 m197
    obtain ⟨h197,l278⟩ := l197.taken (j:=278) e run197
    have r197 : Recorded c (event c.base 197) m197 m278 := h197.recorded rfl
    refine ⟨m278, (r196 (r197 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m197,m196,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m197,m196,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p196_12 : m196.regs.get? .x12 = some (c.a.state) := by
      simp (disch := decide) only [m196,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok196 : c.access (c.a.state+1216) 8 := (.inl ⟨rfl, .inr (.inr (.inr ⟨1216, by decide, by decide, rfl⟩))⟩)
    have value196 : loadWord p m196 (c.a.state+1216) = c.a.q.state 1216 := by
      exact h.fixed.inputs.owns155_155  _seen _safe
    let m197 := advanceRegister c.base 196 m196 .x15 (c.a.q.state 1216)
    obtain ⟨h196,l197⟩ := l196.load (j:=197) (ptr:=c.a.state) (a:=c.a.state+1216) (word:=c.a.q.state 1216) e
      (.Regidx 12) (.Regidx 15) 1216 .x15 id rfl ok196 (e.readAligned _ _ ok196) rfl
      (reg12 _ _ ((prepare_read (by decide)).trans p196_12)) value196 put15 rfl (by decide) rfl
    have r196 : Recorded c (event c.base 196 (some (c.a.state+1216,8))) m196 m197 := by
      apply h196.recorded
      change event c.base 196 ((m196.regs.get? .x12).map fun a => (a+1216#64,8)) = _
      rw [p196_12]; rfl
    have p197_15 : m197.regs.get? .x15 = some (c.a.q.state 1216) := by
      simp (disch := decide) only [m197,m196,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run197 := (stepBranch (j:=278) (k:=198) e l197 324
      (.Regidx 15) (.Regidx 0) .BEQ (c.a.q.state 1216) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p197_15)) rfl).1
    have test197 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.a.q.state 1216) (0#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test197] at run197
    let m198 := proceed c.base 197 m197
    obtain ⟨h197,l198⟩ := l197.fall (j:=198) e rfl run197
    have r197 : Recorded c (event c.base 197) m197 m198 := h197.recorded rfl
    refine ⟨m198, (r196 (r197 (.done _))), h.fixed.update l198.stable ?_ l198.loaded rfl, l198.pc, ?_⟩
    · simp (disch := decide) only [m198,m197,m196,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs158,m198,m197,m196,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock158 (e : Boundary c p s) : Advances c p s (.g158) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 198) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m198 := t
  have l198 : Live c p s m198 198 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 198 (some (c.a.input + word 24,8)), event c.base 199 none, event c.base 200 none] u ∧ AtGate c p s x u (if c.a.q.event 24 < 1#64 then .bad else .g160)
  split
  · rename_i hb
    have p198_10 : m198.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m198,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok198 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value198 : loadWord p m198 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns158_158  _seen _safe
    let m199 := advanceRegister c.base 198 m198 .x15 (c.a.q.event 24)
    obtain ⟨h198,l199⟩ := l198.load (j:=199) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok198 (e.readAligned _ _ ok198) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p198_10)) value198 put15 rfl (by decide) rfl
    have r198 : Recorded c (event c.base 198 (some (c.a.input+24,8))) m198 m199 := by
      apply h198.recorded
      change event c.base 198 ((m198.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p198_10]; rfl
    have ex199 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 199 m199) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m200 := advanceRegister c.base 199 m199 .x5 (1#64)
    obtain ⟨h199,l200⟩ := l199.writeReg (j:=200) e .x5 (1#64) rfl (by decide) rfl ex199
    have r199 : Recorded c (event c.base 199) m199 m200 := h199.recorded rfl
    have p200_15 : m200.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m200,m199,m198,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p200_5 : m200.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m200,m199,m198,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run200 := (stepBranch (j:=278) (k:=201) e l200 312
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 24) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p200_15)) (reg5 _ _ ((prepare_read (by decide)).trans p200_5))).1
    have test200 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 24) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test200] at run200
    let m278 := redirect c.base 200 278 m200
    obtain ⟨h200,l278⟩ := l200.taken (j:=278) e run200
    have r200 : Recorded c (event c.base 200) m200 m278 := h200.recorded rfl
    refine ⟨m278, (r198 (r199 (r200 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m200,m199,m198,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m200,m199,m198,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p198_10 : m198.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m198,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok198 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value198 : loadWord p m198 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns158_158  _seen _safe
    let m199 := advanceRegister c.base 198 m198 .x15 (c.a.q.event 24)
    obtain ⟨h198,l199⟩ := l198.load (j:=199) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok198 (e.readAligned _ _ ok198) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p198_10)) value198 put15 rfl (by decide) rfl
    have r198 : Recorded c (event c.base 198 (some (c.a.input+24,8))) m198 m199 := by
      apply h198.recorded
      change event c.base 198 ((m198.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p198_10]; rfl
    have ex199 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 199 m199) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m200 := advanceRegister c.base 199 m199 .x5 (1#64)
    obtain ⟨h199,l200⟩ := l199.writeReg (j:=200) e .x5 (1#64) rfl (by decide) rfl ex199
    have r199 : Recorded c (event c.base 199) m199 m200 := h199.recorded rfl
    have p200_15 : m200.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m200,m199,m198,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p200_5 : m200.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m200,m199,m198,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run200 := (stepBranch (j:=278) (k:=201) e l200 312
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 24) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p200_15)) (reg5 _ _ ((prepare_read (by decide)).trans p200_5))).1
    have test200 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 24) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test200] at run200
    let m201 := proceed c.base 200 m200
    obtain ⟨h200,l201⟩ := l200.fall (j:=201) e rfl run200
    have r200 : Recorded c (event c.base 200) m200 m201 := h200.recorded rfl
    refine ⟨m201, (r198 (r199 (r200 (.done _)))), h.fixed.update l201.stable ?_ l201.loaded rfl, l201.pc, ?_⟩
    · simp (disch := decide) only [m201,m200,m199,m198,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs160,m201,m200,m199,m198,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock160 (e : Boundary c p s) : Advances c p s (.g160) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 201) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m201 := t
  have l201 : Live c p s m201 201 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 201 none, event c.base 202 none] u ∧ AtGate c p s x u (if c.a.q.event 24 ≥ 257#64 then .bad else .g161)
  split
  · rename_i hb
    have ex201 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 201 m201) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m202 := advanceRegister c.base 201 m201 .x5 (257#64)
    obtain ⟨h201,l202⟩ := l201.writeReg (j:=202) e .x5 (257#64) rfl (by decide) rfl ex201
    have r201 : Recorded c (event c.base 201) m201 m202 := h201.recorded rfl
    have p202_15 : m202.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m202,m201,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p202_5 : m202.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m202,m201,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run202 := (stepBranch (j:=278) (k:=203) e l202 304
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p202_15)) (reg5 _ _ ((prepare_read (by decide)).trans p202_5))).1
    have test202 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (257#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test202] at run202
    let m278 := redirect c.base 202 278 m202
    obtain ⟨h202,l278⟩ := l202.taken (j:=278) e run202
    have r202 : Recorded c (event c.base 202) m202 m278 := h202.recorded rfl
    refine ⟨m278, (r201 (r202 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m202,m201,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m202,m201,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex201 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 201 m201) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m202 := advanceRegister c.base 201 m201 .x5 (257#64)
    obtain ⟨h201,l202⟩ := l201.writeReg (j:=202) e .x5 (257#64) rfl (by decide) rfl ex201
    have r201 : Recorded c (event c.base 201) m201 m202 := h201.recorded rfl
    have p202_15 : m202.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m202,m201,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p202_5 : m202.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m202,m201,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run202 := (stepBranch (j:=278) (k:=203) e l202 304
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p202_15)) (reg5 _ _ ((prepare_read (by decide)).trans p202_5))).1
    have test202 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (257#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test202] at run202
    let m203 := proceed c.base 202 m202
    obtain ⟨h202,l203⟩ := l202.fall (j:=203) e rfl run202
    have r202 : Recorded c (event c.base 202) m202 m203 := h202.recorded rfl
    refine ⟨m203, (r201 (r202 (.done _))), h.fixed.update l203.stable ?_ l203.loaded rfl, l203.pc, ?_⟩
    · simp (disch := decide) only [m203,m202,m201,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs161,m203,m202,m201,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock161 (e : Boundary c p s) : Advances c p s (.g161) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 203) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m203 := t
  have l203 : Live c p s m203 203 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 203 none, event c.base 204 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 32#64) < c.a.q.event 24 then .bad else .g163)
  split
  · rename_i hb
    have p203_13 : m203.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m203,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex203 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 203 m203) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4064
      (reg13 _ _ ((prepare_read (by decide)).trans p203_13)) (put16 _ _)
    have sub203 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4064 = a - 32#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4064#12) = -32#64 from rfl)
    rw [sub203] at ex203
    let m204 := advanceRegister c.base 203 m203 .x16 ((c.a.q.event 0 - 32#64))
    obtain ⟨h203,l204⟩ := l203.writeReg (j:=204) e .x16 ((c.a.q.event 0 - 32#64)) rfl (by decide) rfl ex203
    have r203 : Recorded c (event c.base 203) m203 m204 := h203.recorded rfl
    have p204_16 : m204.regs.get? .x16 = some ((c.a.q.event 0 - 32#64)) := by
      simp (disch := decide) only [m204,m203,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p204_15 : m204.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m204,m203,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run204 := (stepBranch (j:=278) (k:=205) e l204 296
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p204_16)) (reg15 _ _ ((prepare_read (by decide)).trans p204_15))).1
    have test204 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test204] at run204
    let m278 := redirect c.base 204 278 m204
    obtain ⟨h204,l278⟩ := l204.taken (j:=278) e run204
    have r204 : Recorded c (event c.base 204) m204 m278 := h204.recorded rfl
    refine ⟨m278, (r203 (r204 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m204,m203,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m204,m203,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p203_13 : m203.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m203,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex203 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 203 m203) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4064
      (reg13 _ _ ((prepare_read (by decide)).trans p203_13)) (put16 _ _)
    have sub203 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4064 = a - 32#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4064#12) = -32#64 from rfl)
    rw [sub203] at ex203
    let m204 := advanceRegister c.base 203 m203 .x16 ((c.a.q.event 0 - 32#64))
    obtain ⟨h203,l204⟩ := l203.writeReg (j:=204) e .x16 ((c.a.q.event 0 - 32#64)) rfl (by decide) rfl ex203
    have r203 : Recorded c (event c.base 203) m203 m204 := h203.recorded rfl
    have p204_16 : m204.regs.get? .x16 = some ((c.a.q.event 0 - 32#64)) := by
      simp (disch := decide) only [m204,m203,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p204_15 : m204.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m204,m203,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run204 := (stepBranch (j:=278) (k:=205) e l204 296
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p204_16)) (reg15 _ _ ((prepare_read (by decide)).trans p204_15))).1
    have test204 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 32#64)) (c.a.q.event 24) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test204] at run204
    let m205 := proceed c.base 204 m204
    obtain ⟨h204,l205⟩ := l204.fall (j:=205) e rfl run204
    have r204 : Recorded c (event c.base 204) m204 m205 := h204.recorded rfl
    refine ⟨m205, (r203 (r204 (.done _))), h.fixed.update l205.stable ?_ l205.loaded rfl, l205.pc, ?_⟩
    · simp (disch := decide) only [m205,m204,m203,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs163,m205,m204,m203,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
