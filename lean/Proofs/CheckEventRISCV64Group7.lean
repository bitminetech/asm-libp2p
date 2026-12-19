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

theorem advanceBlock130 (e : Boundary c p s) : Advances c p s (.g130) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 161) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m161 := t
  have l161 : Live c p s m161 161 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 161 none, event c.base 162 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 17#64 then .g137 else .g131)
  split
  · rename_i hb
    have ex161 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 161 m161) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 17
      rfl (put5 _ _)
    let m162 := advanceRegister c.base 161 m161 .x5 (17#64)
    obtain ⟨h161,l162⟩ := l161.writeReg (j:=162) e .x5 (17#64) rfl (by decide) rfl ex161
    have r161 : Recorded c (event c.base 161) m161 m162 := h161.recorded rfl
    have p162_14 : m162.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m162,m161,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p162_5 : m162.regs.get? .x5 = some (17#64) := by
      simp (disch := decide) only [m162,m161,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run162 := (stepBranch (j:=171) (k:=163) e l162 36
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (17#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p162_14)) (reg5 _ _ ((prepare_read (by decide)).trans p162_5))).1
    have test162 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (17#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test162] at run162
    let m171 := redirect c.base 162 171 m162
    obtain ⟨h162,l171⟩ := l162.taken (j:=171) e run162
    have r162 : Recorded c (event c.base 162) m162 m171 := h162.recorded rfl
    refine ⟨m171, (r161 (r162 (.done _))), h.fixed.update l171.stable ?_ l171.loaded rfl, l171.pc, ?_⟩
    · simp (disch := decide) only [m171,m162,m161,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs137,m171,m162,m161,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex161 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 161 m161) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 17
      rfl (put5 _ _)
    let m162 := advanceRegister c.base 161 m161 .x5 (17#64)
    obtain ⟨h161,l162⟩ := l161.writeReg (j:=162) e .x5 (17#64) rfl (by decide) rfl ex161
    have r161 : Recorded c (event c.base 161) m161 m162 := h161.recorded rfl
    have p162_14 : m162.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m162,m161,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p162_5 : m162.regs.get? .x5 = some (17#64) := by
      simp (disch := decide) only [m162,m161,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run162 := (stepBranch (j:=171) (k:=163) e l162 36
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (17#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p162_14)) (reg5 _ _ ((prepare_read (by decide)).trans p162_5))).1
    have test162 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (17#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test162] at run162
    let m163 := proceed c.base 162 m162
    obtain ⟨h162,l163⟩ := l162.fall (j:=163) e rfl run162
    have r162 : Recorded c (event c.base 162) m162 m163 := h162.recorded rfl
    refine ⟨m163, (r161 (r162 (.done _))), h.fixed.update l163.stable ?_ l163.loaded rfl, l163.pc, ?_⟩
    · simp (disch := decide) only [m163,m162,m161,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs131,m163,m162,m161,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock131 (e : Boundary c p s) : Advances c p s (.g131) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 163) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m163 := t
  have l163 : Live c p s m163 163 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 163 none, event c.base 164 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 32#64 then .bad else .g132)
  split
  · rename_i hb
    have ex163 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 163 m163) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m164 := advanceRegister c.base 163 m163 .x5 (32#64)
    obtain ⟨h163,l164⟩ := l163.writeReg (j:=164) e .x5 (32#64) rfl (by decide) rfl ex163
    have r163 : Recorded c (event c.base 163) m163 m164 := h163.recorded rfl
    have p164_13 : m164.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m164,m163,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p164_5 : m164.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m164,m163,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run164 := (stepBranch (j:=278) (k:=165) e l164 456
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p164_13)) (reg5 _ _ ((prepare_read (by decide)).trans p164_5))).1
    have test164 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test164] at run164
    let m278 := redirect c.base 164 278 m164
    obtain ⟨h164,l278⟩ := l164.taken (j:=278) e run164
    have r164 : Recorded c (event c.base 164) m164 m278 := h164.recorded rfl
    refine ⟨m278, (r163 (r164 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex163 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 163 m163) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m164 := advanceRegister c.base 163 m163 .x5 (32#64)
    obtain ⟨h163,l164⟩ := l163.writeReg (j:=164) e .x5 (32#64) rfl (by decide) rfl ex163
    have r163 : Recorded c (event c.base 163) m163 m164 := h163.recorded rfl
    have p164_13 : m164.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m164,m163,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p164_5 : m164.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m164,m163,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run164 := (stepBranch (j:=278) (k:=165) e l164 456
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p164_13)) (reg5 _ _ ((prepare_read (by decide)).trans p164_5))).1
    have test164 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test164] at run164
    let m165 := proceed c.base 164 m164
    obtain ⟨h164,l165⟩ := l164.fall (j:=165) e rfl run164
    have r164 : Recorded c (event c.base 164) m164 m165 := h164.recorded rfl
    refine ⟨m165, (r163 (r164 (.done _))), h.fixed.update l165.stable ?_ l165.loaded rfl, l165.pc, ?_⟩
    · simp (disch := decide) only [m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs132,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock132 (e : Boundary c p s) : Advances c p s (.g132) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 165) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) := h.values
  have rev := _regs
  let m165 := t
  have l165 : Live c p s m165 165 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 165 (some (c.a.input + word 24,8)), event c.base 166 none, event c.base 167 none] u ∧ AtGate c p s x u (if c.a.q.event 24 < 1#64 then .bad else .g134)
  split
  · rename_i hb
    have p165_10 : m165.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m165,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
    have ok165 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value165 : loadWord p m165 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns132_132  _seen _safe
    let m166 := advanceRegister c.base 165 m165 .x15 (c.a.q.event 24)
    obtain ⟨h165,l166⟩ := l165.load (j:=166) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok165 (e.readAligned _ _ ok165) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p165_10)) value165 put15 rfl (by decide) rfl
    have r165 : Recorded c (event c.base 165 (some (c.a.input+24,8))) m165 m166 := by
      apply h165.recorded
      change event c.base 165 ((m165.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p165_10]; rfl
    have ex166 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 166 m166) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m167 := advanceRegister c.base 166 m166 .x5 (1#64)
    obtain ⟨h166,l167⟩ := l166.writeReg (j:=167) e .x5 (1#64) rfl (by decide) rfl ex166
    have r166 : Recorded c (event c.base 166) m166 m167 := h166.recorded rfl
    have p167_15 : m167.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m167,m166,m165,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p167_5 : m167.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m167,m166,m165,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run167 := (stepBranch (j:=278) (k:=168) e l167 444
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 24) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p167_15)) (reg5 _ _ ((prepare_read (by decide)).trans p167_5))).1
    have test167 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 24) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test167] at run167
    let m278 := redirect c.base 167 278 m167
    obtain ⟨h167,l278⟩ := l167.taken (j:=278) e run167
    have r167 : Recorded c (event c.base 167) m167 m278 := h167.recorded rfl
    refine ⟨m278, (r165 (r166 (r167 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m167,m166,m165,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m167,m166,m165,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p165_10 : m165.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m165,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
    have ok165 : c.access (c.a.input+24) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨24, _safe, by decide, rfl⟩))⟩)
    have value165 : loadWord p m165 (c.a.input+24) = c.a.q.event 24 := by
      exact h.fixed.inputs.owns132_132  _seen _safe
    let m166 := advanceRegister c.base 165 m165 .x15 (c.a.q.event 24)
    obtain ⟨h165,l166⟩ := l165.load (j:=166) (ptr:=c.a.input) (a:=c.a.input+24) (word:=c.a.q.event 24) e
      (.Regidx 10) (.Regidx 15) 24 .x15 id rfl ok165 (e.readAligned _ _ ok165) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p165_10)) value165 put15 rfl (by decide) rfl
    have r165 : Recorded c (event c.base 165 (some (c.a.input+24,8))) m165 m166 := by
      apply h165.recorded
      change event c.base 165 ((m165.regs.get? .x10).map fun a => (a+24#64,8)) = _
      rw [p165_10]; rfl
    have ex166 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 166 m166) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m167 := advanceRegister c.base 166 m166 .x5 (1#64)
    obtain ⟨h166,l167⟩ := l166.writeReg (j:=167) e .x5 (1#64) rfl (by decide) rfl ex166
    have r166 : Recorded c (event c.base 166) m166 m167 := h166.recorded rfl
    have p167_15 : m167.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m167,m166,m165,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p167_5 : m167.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m167,m166,m165,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run167 := (stepBranch (j:=278) (k:=168) e l167 444
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 24) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p167_15)) (reg5 _ _ ((prepare_read (by decide)).trans p167_5))).1
    have test167 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 24) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test167] at run167
    let m168 := proceed c.base 167 m167
    obtain ⟨h167,l168⟩ := l167.fall (j:=168) e rfl run167
    have r167 : Recorded c (event c.base 167) m167 m168 := h167.recorded rfl
    refine ⟨m168, (r165 (r166 (r167 (.done _)))), h.fixed.update l168.stable ?_ l168.loaded rfl, l168.pc, ?_⟩
    · simp (disch := decide) only [m168,m167,m166,m165,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
    simp (disch := decide) only [regs134,m168,m167,m166,m165,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock134 (e : Boundary c p s) : Advances c p s (.g134) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 168) := h.pc
  have _regs : t.regs.get? .x15 = some (c.a.q.event 24) := h.values
  have rv := _regs
  let m168 := t
  have l168 : Live c p s m168 168 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 168 none, event c.base 169 none] u ∧ AtGate c p s x u (if c.a.q.event 24 ≥ 4#64 then .bad else .g135)
  split
  · rename_i hb
    have ex168 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 168 m168) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
      rfl (put5 _ _)
    let m169 := advanceRegister c.base 168 m168 .x5 (4#64)
    obtain ⟨h168,l169⟩ := l168.writeReg (j:=169) e .x5 (4#64) rfl (by decide) rfl ex168
    have r168 : Recorded c (event c.base 168) m168 m169 := h168.recorded rfl
    have p169_15 : m169.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m169,m168,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p169_5 : m169.regs.get? .x5 = some (4#64) := by
      simp (disch := decide) only [m169,m168,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run169 := (stepBranch (j:=278) (k:=170) e l169 436
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (4#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p169_15)) (reg5 _ _ ((prepare_read (by decide)).trans p169_5))).1
    have test169 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (4#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test169] at run169
    let m278 := redirect c.base 169 278 m169
    obtain ⟨h169,l278⟩ := l169.taken (j:=278) e run169
    have r169 : Recorded c (event c.base 169) m169 m278 := h169.recorded rfl
    refine ⟨m278, (r168 (r169 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m169,m168,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m169,m168,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex168 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 168 m168) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 4
      rfl (put5 _ _)
    let m169 := advanceRegister c.base 168 m168 .x5 (4#64)
    obtain ⟨h168,l169⟩ := l168.writeReg (j:=169) e .x5 (4#64) rfl (by decide) rfl ex168
    have r168 : Recorded c (event c.base 168) m168 m169 := h168.recorded rfl
    have p169_15 : m169.regs.get? .x15 = some (c.a.q.event 24) := by
      simp (disch := decide) only [m169,m168,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p169_5 : m169.regs.get? .x5 = some (4#64) := by
      simp (disch := decide) only [m169,m168,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run169 := (stepBranch (j:=278) (k:=170) e l169 436
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 24) (4#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p169_15)) (reg5 _ _ ((prepare_read (by decide)).trans p169_5))).1
    have test169 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 24) (4#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test169] at run169
    let m170 := proceed c.base 169 m169
    obtain ⟨h169,l170⟩ := l169.fall (j:=170) e rfl run169
    have r169 : Recorded c (event c.base 169) m169 m170 := h169.recorded rfl
    refine ⟨m170, (r168 (r169 (.done _))), h.fixed.update l170.stable ?_ l170.loaded rfl, l170.pc, ?_⟩
    · simp (disch := decide) only [m170,m169,m168,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack]
    simp (disch := decide) only [regs135,m170,m169,m168,advance_known,advance_other,store_other,redirected,proceeded,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock135 (e : Boundary c p s) : Advances c p s (.g135) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 170) := h.pc
  have _regs : True := h.values
  let m170 := t
  have l170 : Live c p s m170 170 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 170 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 170 280 m170
  obtain ⟨h170,l280⟩ := stepJump (j:=280) e l170 440 rfl rfl
  have r170 : Recorded c (event c.base 170) m170 m280 := h170.recorded rfl
  refine ⟨m280, (r170 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m170,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m170,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock137 (e : Boundary c p s) : Advances c p s (.g137) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 171) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m171 := t
  have l171 : Live c p s m171 171 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 171 none, event c.base 172 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 18#64 then .g141 else .g138)
  split
  · rename_i hb
    have ex171 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 171 m171) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 18
      rfl (put5 _ _)
    let m172 := advanceRegister c.base 171 m171 .x5 (18#64)
    obtain ⟨h171,l172⟩ := l171.writeReg (j:=172) e .x5 (18#64) rfl (by decide) rfl ex171
    have r171 : Recorded c (event c.base 171) m171 m172 := h171.recorded rfl
    have p172_14 : m172.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m172,m171,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p172_5 : m172.regs.get? .x5 = some (18#64) := by
      simp (disch := decide) only [m172,m171,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run172 := (stepBranch (j:=176) (k:=173) e l172 16
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (18#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p172_14)) (reg5 _ _ ((prepare_read (by decide)).trans p172_5))).1
    have test172 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (18#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test172] at run172
    let m176 := redirect c.base 172 176 m172
    obtain ⟨h172,l176⟩ := l172.taken (j:=176) e run172
    have r172 : Recorded c (event c.base 172) m172 m176 := h172.recorded rfl
    refine ⟨m176, (r171 (r172 (.done _))), h.fixed.update l176.stable ?_ l176.loaded rfl, l176.pc, ?_⟩
    · simp (disch := decide) only [m176,m172,m171,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs141,m176,m172,m171,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex171 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 171 m171) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 18
      rfl (put5 _ _)
    let m172 := advanceRegister c.base 171 m171 .x5 (18#64)
    obtain ⟨h171,l172⟩ := l171.writeReg (j:=172) e .x5 (18#64) rfl (by decide) rfl ex171
    have r171 : Recorded c (event c.base 171) m171 m172 := h171.recorded rfl
    have p172_14 : m172.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m172,m171,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p172_5 : m172.regs.get? .x5 = some (18#64) := by
      simp (disch := decide) only [m172,m171,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run172 := (stepBranch (j:=176) (k:=173) e l172 16
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (18#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p172_14)) (reg5 _ _ ((prepare_read (by decide)).trans p172_5))).1
    have test172 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (18#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test172] at run172
    let m173 := proceed c.base 172 m172
    obtain ⟨h172,l173⟩ := l172.fall (j:=173) e rfl run172
    have r172 : Recorded c (event c.base 172) m172 m173 := h172.recorded rfl
    refine ⟨m173, (r171 (r172 (.done _))), h.fixed.update l173.stable ?_ l173.loaded rfl, l173.pc, ?_⟩
    · simp (disch := decide) only [m173,m172,m171,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs138,m173,m172,m171,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock138 (e : Boundary c p s) : Advances c p s (.g138) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 173) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  have rsz := _regs
  let m173 := t
  have l173 : Live c p s m173 173 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 173 none, event c.base 174 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 32#64 then .bad else .g139)
  split
  · rename_i hb
    have ex173 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 173 m173) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m174 := advanceRegister c.base 173 m173 .x5 (32#64)
    obtain ⟨h173,l174⟩ := l173.writeReg (j:=174) e .x5 (32#64) rfl (by decide) rfl ex173
    have r173 : Recorded c (event c.base 173) m173 m174 := h173.recorded rfl
    have p174_13 : m174.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m174,m173,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p174_5 : m174.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m174,m173,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run174 := (stepBranch (j:=278) (k:=175) e l174 416
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p174_13)) (reg5 _ _ ((prepare_read (by decide)).trans p174_5))).1
    have test174 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test174] at run174
    let m278 := redirect c.base 174 278 m174
    obtain ⟨h174,l278⟩ := l174.taken (j:=278) e run174
    have r174 : Recorded c (event c.base 174) m174 m278 := h174.recorded rfl
    refine ⟨m278, (r173 (r174 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m174,m173,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m174,m173,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex173 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 173 m173) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m174 := advanceRegister c.base 173 m173 .x5 (32#64)
    obtain ⟨h173,l174⟩ := l173.writeReg (j:=174) e .x5 (32#64) rfl (by decide) rfl ex173
    have r173 : Recorded c (event c.base 173) m173 m174 := h173.recorded rfl
    have p174_13 : m174.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m174,m173,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p174_5 : m174.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m174,m173,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run174 := (stepBranch (j:=278) (k:=175) e l174 416
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p174_13)) (reg5 _ _ ((prepare_read (by decide)).trans p174_5))).1
    have test174 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test174] at run174
    let m175 := proceed c.base 174 m174
    obtain ⟨h174,l175⟩ := l174.fall (j:=175) e rfl run174
    have r174 : Recorded c (event c.base 174) m174 m175 := h174.recorded rfl
    refine ⟨m175, (r173 (r174 (.done _))), h.fixed.update l175.stable ?_ l175.loaded rfl, l175.pc, ?_⟩
    · simp (disch := decide) only [m175,m174,m173,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack]
    simp (disch := decide) only [regs139,m175,m174,m173,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock139 (e : Boundary c p s) : Advances c p s (.g139) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 175) := h.pc
  have _regs : True := h.values
  let m175 := t
  have l175 : Live c p s m175 175 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 175 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 175 280 m175
  obtain ⟨h175,l280⟩ := stepJump (j:=280) e l175 420 rfl rfl
  have r175 : Recorded c (event c.base 175) m175 m280 := h175.recorded rfl
  refine ⟨m280, (r175 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m175,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m175,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock141 (e : Boundary c p s) : Advances c p s (.g141) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 176) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m176 := t
  have l176 : Live c p s m176 176 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 176 none, event c.base 177 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 19#64 then .g150 else .g142)
  split
  · rename_i hb
    have ex176 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 176 m176) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 19
      rfl (put5 _ _)
    let m177 := advanceRegister c.base 176 m176 .x5 (19#64)
    obtain ⟨h176,l177⟩ := l176.writeReg (j:=177) e .x5 (19#64) rfl (by decide) rfl ex176
    have r176 : Recorded c (event c.base 176) m176 m177 := h176.recorded rfl
    have p177_14 : m177.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m177,m176,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p177_5 : m177.regs.get? .x5 = some (19#64) := by
      simp (disch := decide) only [m177,m176,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run177 := (stepBranch (j:=188) (k:=178) e l177 44
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (19#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p177_14)) (reg5 _ _ ((prepare_read (by decide)).trans p177_5))).1
    have test177 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (19#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test177] at run177
    let m188 := redirect c.base 177 188 m177
    obtain ⟨h177,l188⟩ := l177.taken (j:=188) e run177
    have r177 : Recorded c (event c.base 177) m177 m188 := h177.recorded rfl
    refine ⟨m188, (r176 (r177 (.done _))), h.fixed.update l188.stable ?_ l188.loaded rfl, l188.pc, ?_⟩
    · simp (disch := decide) only [m188,m177,m176,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs150,m188,m177,m176,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex176 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 176 m176) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 19
      rfl (put5 _ _)
    let m177 := advanceRegister c.base 176 m176 .x5 (19#64)
    obtain ⟨h176,l177⟩ := l176.writeReg (j:=177) e .x5 (19#64) rfl (by decide) rfl ex176
    have r176 : Recorded c (event c.base 176) m176 m177 := h176.recorded rfl
    have p177_14 : m177.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m177,m176,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p177_5 : m177.regs.get? .x5 = some (19#64) := by
      simp (disch := decide) only [m177,m176,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run177 := (stepBranch (j:=188) (k:=178) e l177 44
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (19#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p177_14)) (reg5 _ _ ((prepare_read (by decide)).trans p177_5))).1
    have test177 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (19#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test177] at run177
    let m178 := proceed c.base 177 m177
    obtain ⟨h177,l178⟩ := l177.fall (j:=178) e rfl run177
    have r177 : Recorded c (event c.base 177) m177 m178 := h177.recorded rfl
    refine ⟨m178, (r176 (r177 (.done _))), h.fixed.update l178.stable ?_ l178.loaded rfl, l178.pc, ?_⟩
    · simp (disch := decide) only [m178,m177,m176,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs142,m178,m177,m176,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock142 (e : Boundary c p s) : Advances c p s (.g142) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 178) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m178 := t
  have l178 : Live c p s m178 178 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 178 none, event c.base 179 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 160#64 then .bad else .g143)
  split
  · rename_i hb
    have ex178 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 178 m178) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 160
      rfl (put5 _ _)
    let m179 := advanceRegister c.base 178 m178 .x5 (160#64)
    obtain ⟨h178,l179⟩ := l178.writeReg (j:=179) e .x5 (160#64) rfl (by decide) rfl ex178
    have r178 : Recorded c (event c.base 178) m178 m179 := h178.recorded rfl
    have p179_13 : m179.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p179_5 : m179.regs.get? .x5 = some (160#64) := by
      simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run179 := (stepBranch (j:=278) (k:=180) e l179 396
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (160#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p179_13)) (reg5 _ _ ((prepare_read (by decide)).trans p179_5))).1
    have test179 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (160#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test179] at run179
    let m278 := redirect c.base 179 278 m179
    obtain ⟨h179,l278⟩ := l179.taken (j:=278) e run179
    have r179 : Recorded c (event c.base 179) m179 m278 := h179.recorded rfl
    refine ⟨m278, (r178 (r179 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex178 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 178 m178) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 160
      rfl (put5 _ _)
    let m179 := advanceRegister c.base 178 m178 .x5 (160#64)
    obtain ⟨h178,l179⟩ := l178.writeReg (j:=179) e .x5 (160#64) rfl (by decide) rfl ex178
    have r178 : Recorded c (event c.base 178) m178 m179 := h178.recorded rfl
    have p179_13 : m179.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p179_5 : m179.regs.get? .x5 = some (160#64) := by
      simp (disch := decide) only [m179,m178,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run179 := (stepBranch (j:=278) (k:=180) e l179 396
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (160#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p179_13)) (reg5 _ _ ((prepare_read (by decide)).trans p179_5))).1
    have test179 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (160#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test179] at run179
    let m180 := proceed c.base 179 m179
    obtain ⟨h179,l180⟩ := l179.fall (j:=180) e rfl run179
    have r179 : Recorded c (event c.base 179) m179 m180 := h179.recorded rfl
    refine ⟨m180, (r178 (r179 (.done _))), h.fixed.update l180.stable ?_ l180.loaded rfl, l180.pc, ?_⟩
    · simp (disch := decide) only [m180,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs143,m180,m179,m178,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock143 (e : Boundary c p s) : Advances c p s (.g143) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 180) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m180 := t
  have l180 : Live c p s m180 180 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 180 (some (c.a.input + word 16,8)), event c.base 181 none, event c.base 182 none] u ∧ AtGate c p s x u (if c.a.q.event 16 < 1#64 then .bad else .g145)
  split
  · rename_i hb
    have p180_10 : m180.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m180,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok180 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value180 : loadWord p m180 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns143_143  _seen _safe
    let m181 := advanceRegister c.base 180 m180 .x15 (c.a.q.event 16)
    obtain ⟨h180,l181⟩ := l180.load (j:=181) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok180 (e.readAligned _ _ ok180) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p180_10)) value180 put15 rfl (by decide) rfl
    have r180 : Recorded c (event c.base 180 (some (c.a.input+16,8))) m180 m181 := by
      apply h180.recorded
      change event c.base 180 ((m180.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p180_10]; rfl
    have ex181 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 181 m181) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m182 := advanceRegister c.base 181 m181 .x5 (1#64)
    obtain ⟨h181,l182⟩ := l181.writeReg (j:=182) e .x5 (1#64) rfl (by decide) rfl ex181
    have r181 : Recorded c (event c.base 181) m181 m182 := h181.recorded rfl
    have p182_15 : m182.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m182,m181,m180,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p182_5 : m182.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m182,m181,m180,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run182 := (stepBranch (j:=278) (k:=183) e l182 384
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 16) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p182_15)) (reg5 _ _ ((prepare_read (by decide)).trans p182_5))).1
    have test182 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 16) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test182] at run182
    let m278 := redirect c.base 182 278 m182
    obtain ⟨h182,l278⟩ := l182.taken (j:=278) e run182
    have r182 : Recorded c (event c.base 182) m182 m278 := h182.recorded rfl
    refine ⟨m278, (r180 (r181 (r182 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m182,m181,m180,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m182,m181,m180,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p180_10 : m180.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m180,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok180 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value180 : loadWord p m180 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns143_143  _seen _safe
    let m181 := advanceRegister c.base 180 m180 .x15 (c.a.q.event 16)
    obtain ⟨h180,l181⟩ := l180.load (j:=181) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok180 (e.readAligned _ _ ok180) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p180_10)) value180 put15 rfl (by decide) rfl
    have r180 : Recorded c (event c.base 180 (some (c.a.input+16,8))) m180 m181 := by
      apply h180.recorded
      change event c.base 180 ((m180.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p180_10]; rfl
    have ex181 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 181 m181) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m182 := advanceRegister c.base 181 m181 .x5 (1#64)
    obtain ⟨h181,l182⟩ := l181.writeReg (j:=182) e .x5 (1#64) rfl (by decide) rfl ex181
    have r181 : Recorded c (event c.base 181) m181 m182 := h181.recorded rfl
    have p182_15 : m182.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m182,m181,m180,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p182_5 : m182.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m182,m181,m180,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run182 := (stepBranch (j:=278) (k:=183) e l182 384
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 16) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p182_15)) (reg5 _ _ ((prepare_read (by decide)).trans p182_5))).1
    have test182 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 16) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test182] at run182
    let m183 := proceed c.base 182 m182
    obtain ⟨h182,l183⟩ := l182.fall (j:=183) e rfl run182
    have r182 : Recorded c (event c.base 182) m182 m183 := h182.recorded rfl
    refine ⟨m183, (r180 (r181 (r182 (.done _)))), h.fixed.update l183.stable ?_ l183.loaded rfl, l183.pc, ?_⟩
    · simp (disch := decide) only [m183,m182,m181,m180,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs145,m183,m182,m181,m180,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
