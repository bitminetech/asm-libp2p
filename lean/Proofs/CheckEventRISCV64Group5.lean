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

theorem advanceBlock93 (e : Boundary c p s) : Advances c p s (.g93) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 115) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m115 := t
  have l115 : Live c p s m115 115 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 115 none, event c.base 116 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 24#64) < c.a.q.event 16 then .bad else .g95)
  split
  · rename_i hb
    have p115_13 : m115.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m115,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex115 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 115 m115) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4072
      (reg13 _ _ ((prepare_read (by decide)).trans p115_13)) (put16 _ _)
    have sub115 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4072 = a - 24#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4072#12) = -24#64 from rfl)
    rw [sub115] at ex115
    let m116 := advanceRegister c.base 115 m115 .x16 ((c.a.q.event 0 - 24#64))
    obtain ⟨h115,l116⟩ := l115.writeReg (j:=116) e .x16 ((c.a.q.event 0 - 24#64)) rfl (by decide) rfl ex115
    have r115 : Recorded c (event c.base 115) m115 m116 := h115.recorded rfl
    have p116_16 : m116.regs.get? .x16 = some ((c.a.q.event 0 - 24#64)) := by
      simp (disch := decide) only [m116,m115,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p116_15 : m116.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m116,m115,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run116 := (stepBranch (j:=278) (k:=117) e l116 648
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p116_16)) (reg15 _ _ ((prepare_read (by decide)).trans p116_15))).1
    have test116 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test116] at run116
    let m278 := redirect c.base 116 278 m116
    obtain ⟨h116,l278⟩ := l116.taken (j:=278) e run116
    have r116 : Recorded c (event c.base 116) m116 m278 := h116.recorded rfl
    refine ⟨m278, (r115 (r116 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m116,m115,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m116,m115,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p115_13 : m115.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m115,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex115 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 115 m115) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4072
      (reg13 _ _ ((prepare_read (by decide)).trans p115_13)) (put16 _ _)
    have sub115 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4072 = a - 24#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4072#12) = -24#64 from rfl)
    rw [sub115] at ex115
    let m116 := advanceRegister c.base 115 m115 .x16 ((c.a.q.event 0 - 24#64))
    obtain ⟨h115,l116⟩ := l115.writeReg (j:=116) e .x16 ((c.a.q.event 0 - 24#64)) rfl (by decide) rfl ex115
    have r115 : Recorded c (event c.base 115) m115 m116 := h115.recorded rfl
    have p116_16 : m116.regs.get? .x16 = some ((c.a.q.event 0 - 24#64)) := by
      simp (disch := decide) only [m116,m115,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p116_15 : m116.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m116,m115,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run116 := (stepBranch (j:=278) (k:=117) e l116 648
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p116_16)) (reg15 _ _ ((prepare_read (by decide)).trans p116_15))).1
    have test116 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test116] at run116
    let m117 := proceed c.base 116 m116
    obtain ⟨h116,l117⟩ := l116.fall (j:=117) e rfl run116
    have r116 : Recorded c (event c.base 116) m116 m117 := h116.recorded rfl
    refine ⟨m117, (r115 (r116 (.done _))), h.fixed.update l117.stable ?_ l117.loaded rfl, l117.pc, ?_⟩
    · simp (disch := decide) only [m117,m116,m115,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs95,m117,m116,m115,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock95 (e : Boundary c p s) : Advances c p s (.g95) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 117) := h.pc
  have _regs : True := h.values
  let m117 := t
  have l117 : Live c p s m117 117 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 117 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 117 280 m117
  obtain ⟨h117,l280⟩ := stepJump (j:=280) e l117 652 rfl rfl
  have r117 : Recorded c (event c.base 117) m117 m280 := h117.recorded rfl
  refine ⟨m280, (r117 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m117,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m117,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock97 (e : Boundary c p s) : Advances c p s (.g97) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 118) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m118 := t
  have l118 : Live c p s m118 118 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 118 none, event c.base 119 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 14#64 then .g105 else .g98)
  split
  · rename_i hb
    have ex118 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 118 m118) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 14
      rfl (put5 _ _)
    let m119 := advanceRegister c.base 118 m118 .x5 (14#64)
    obtain ⟨h118,l119⟩ := l118.writeReg (j:=119) e .x5 (14#64) rfl (by decide) rfl ex118
    have r118 : Recorded c (event c.base 118) m118 m119 := h118.recorded rfl
    have p119_14 : m119.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m119,m118,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p119_5 : m119.regs.get? .x5 = some (14#64) := by
      simp (disch := decide) only [m119,m118,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run119 := (stepBranch (j:=128) (k:=120) e l119 36
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (14#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p119_14)) (reg5 _ _ ((prepare_read (by decide)).trans p119_5))).1
    have test119 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (14#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test119] at run119
    let m128 := redirect c.base 119 128 m119
    obtain ⟨h119,l128⟩ := l119.taken (j:=128) e run119
    have r119 : Recorded c (event c.base 119) m119 m128 := h119.recorded rfl
    refine ⟨m128, (r118 (r119 (.done _))), h.fixed.update l128.stable ?_ l128.loaded rfl, l128.pc, ?_⟩
    · simp (disch := decide) only [m128,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs105,m128,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex118 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 118 m118) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 14
      rfl (put5 _ _)
    let m119 := advanceRegister c.base 118 m118 .x5 (14#64)
    obtain ⟨h118,l119⟩ := l118.writeReg (j:=119) e .x5 (14#64) rfl (by decide) rfl ex118
    have r118 : Recorded c (event c.base 118) m118 m119 := h118.recorded rfl
    have p119_14 : m119.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m119,m118,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p119_5 : m119.regs.get? .x5 = some (14#64) := by
      simp (disch := decide) only [m119,m118,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run119 := (stepBranch (j:=128) (k:=120) e l119 36
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (14#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p119_14)) (reg5 _ _ ((prepare_read (by decide)).trans p119_5))).1
    have test119 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (14#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test119] at run119
    let m120 := proceed c.base 119 m119
    obtain ⟨h119,l120⟩ := l119.fall (j:=120) e rfl run119
    have r119 : Recorded c (event c.base 119) m119 m120 := h119.recorded rfl
    refine ⟨m120, (r118 (r119 (.done _))), h.fixed.update l120.stable ?_ l120.loaded rfl, l120.pc, ?_⟩
    · simp (disch := decide) only [m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs98,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock98 (e : Boundary c p s) : Advances c p s (.g98) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 120) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rsz⟩
  let m120 := t
  have l120 : Live c p s m120 120 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 120 (some (c.a.input + word 16,8)), event c.base 121 none, event c.base 122 none] u ∧ AtGate c p s x u (if c.a.q.event 16 < 1#64 then .bad else .g100)
  split
  · rename_i hb
    have p120_10 : m120.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m120,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok120 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value120 : loadWord p m120 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns98_98  _seen _safe
    let m121 := advanceRegister c.base 120 m120 .x15 (c.a.q.event 16)
    obtain ⟨h120,l121⟩ := l120.load (j:=121) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok120 (e.readAligned _ _ ok120) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p120_10)) value120 put15 rfl (by decide) rfl
    have r120 : Recorded c (event c.base 120 (some (c.a.input+16,8))) m120 m121 := by
      apply h120.recorded
      change event c.base 120 ((m120.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p120_10]; rfl
    have ex121 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 121 m121) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m122 := advanceRegister c.base 121 m121 .x5 (1#64)
    obtain ⟨h121,l122⟩ := l121.writeReg (j:=122) e .x5 (1#64) rfl (by decide) rfl ex121
    have r121 : Recorded c (event c.base 121) m121 m122 := h121.recorded rfl
    have p122_15 : m122.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p122_5 : m122.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run122 := (stepBranch (j:=278) (k:=123) e l122 624
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 16) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p122_15)) (reg5 _ _ ((prepare_read (by decide)).trans p122_5))).1
    have test122 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 16) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test122] at run122
    let m278 := redirect c.base 122 278 m122
    obtain ⟨h122,l278⟩ := l122.taken (j:=278) e run122
    have r122 : Recorded c (event c.base 122) m122 m278 := h122.recorded rfl
    refine ⟨m278, (r120 (r121 (r122 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p120_10 : m120.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m120,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    have ok120 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value120 : loadWord p m120 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns98_98  _seen _safe
    let m121 := advanceRegister c.base 120 m120 .x15 (c.a.q.event 16)
    obtain ⟨h120,l121⟩ := l120.load (j:=121) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok120 (e.readAligned _ _ ok120) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p120_10)) value120 put15 rfl (by decide) rfl
    have r120 : Recorded c (event c.base 120 (some (c.a.input+16,8))) m120 m121 := by
      apply h120.recorded
      change event c.base 120 ((m120.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p120_10]; rfl
    have ex121 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 121 m121) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m122 := advanceRegister c.base 121 m121 .x5 (1#64)
    obtain ⟨h121,l122⟩ := l121.writeReg (j:=122) e .x5 (1#64) rfl (by decide) rfl ex121
    have r121 : Recorded c (event c.base 121) m121 m122 := h121.recorded rfl
    have p122_15 : m122.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p122_5 : m122.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run122 := (stepBranch (j:=278) (k:=123) e l122 624
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 16) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p122_15)) (reg5 _ _ ((prepare_read (by decide)).trans p122_5))).1
    have test122 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 16) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test122] at run122
    let m123 := proceed c.base 122 m122
    obtain ⟨h122,l123⟩ := l122.fall (j:=123) e rfl run122
    have r122 : Recorded c (event c.base 122) m122 m123 := h122.recorded rfl
    refine ⟨m123, (r120 (r121 (r122 (.done _)))), h.fixed.update l123.stable ?_ l123.loaded rfl, l123.pc, ?_⟩
    · simp (disch := decide) only [m123,m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack]
    simp (disch := decide) only [regs100,m123,m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,rev,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock100 (e : Boundary c p s) : Advances c p s (.g100) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 123) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m123 := t
  have l123 : Live c p s m123 123 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 123 none, event c.base 124 none] u ∧ AtGate c p s x u (if c.a.q.event 16 ≥ 257#64 then .bad else .g101)
  split
  · rename_i hb
    have ex123 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 123 m123) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m124 := advanceRegister c.base 123 m123 .x5 (257#64)
    obtain ⟨h123,l124⟩ := l123.writeReg (j:=124) e .x5 (257#64) rfl (by decide) rfl ex123
    have r123 : Recorded c (event c.base 123) m123 m124 := h123.recorded rfl
    have p124_15 : m124.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m124,m123,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p124_5 : m124.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m124,m123,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run124 := (stepBranch (j:=278) (k:=125) e l124 616
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p124_15)) (reg5 _ _ ((prepare_read (by decide)).trans p124_5))).1
    have test124 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (257#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test124] at run124
    let m278 := redirect c.base 124 278 m124
    obtain ⟨h124,l278⟩ := l124.taken (j:=278) e run124
    have r124 : Recorded c (event c.base 124) m124 m278 := h124.recorded rfl
    refine ⟨m278, (r123 (r124 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m124,m123,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m124,m123,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex123 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 123 m123) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
      rfl (put5 _ _)
    let m124 := advanceRegister c.base 123 m123 .x5 (257#64)
    obtain ⟨h123,l124⟩ := l123.writeReg (j:=124) e .x5 (257#64) rfl (by decide) rfl ex123
    have r123 : Recorded c (event c.base 123) m123 m124 := h123.recorded rfl
    have p124_15 : m124.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m124,m123,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p124_5 : m124.regs.get? .x5 = some (257#64) := by
      simp (disch := decide) only [m124,m123,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run124 := (stepBranch (j:=278) (k:=125) e l124 616
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (257#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p124_15)) (reg5 _ _ ((prepare_read (by decide)).trans p124_5))).1
    have test124 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (257#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test124] at run124
    let m125 := proceed c.base 124 m124
    obtain ⟨h124,l125⟩ := l124.fall (j:=125) e rfl run124
    have r124 : Recorded c (event c.base 124) m124 m125 := h124.recorded rfl
    refine ⟨m125, (r123 (r124 (.done _))), h.fixed.update l125.stable ?_ l125.loaded rfl, l125.pc, ?_⟩
    · simp (disch := decide) only [m125,m124,m123,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs101,m125,m124,m123,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock101 (e : Boundary c p s) : Advances c p s (.g101) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 125) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16) := h.values
  rcases _regs with ⟨rsz,rv⟩
  let m125 := t
  have l125 : Live c p s m125 125 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 125 none, event c.base 126 none] u ∧ AtGate c p s x u (if (c.a.q.event 0 - 24#64) < c.a.q.event 16 then .bad else .g103)
  split
  · rename_i hb
    have p125_13 : m125.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m125,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex125 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 125 m125) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4072
      (reg13 _ _ ((prepare_read (by decide)).trans p125_13)) (put16 _ _)
    have sub125 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4072 = a - 24#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4072#12) = -24#64 from rfl)
    rw [sub125] at ex125
    let m126 := advanceRegister c.base 125 m125 .x16 ((c.a.q.event 0 - 24#64))
    obtain ⟨h125,l126⟩ := l125.writeReg (j:=126) e .x16 ((c.a.q.event 0 - 24#64)) rfl (by decide) rfl ex125
    have r125 : Recorded c (event c.base 125) m125 m126 := h125.recorded rfl
    have p126_16 : m126.regs.get? .x16 = some ((c.a.q.event 0 - 24#64)) := by
      simp (disch := decide) only [m126,m125,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p126_15 : m126.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m126,m125,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run126 := (stepBranch (j:=278) (k:=127) e l126 608
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p126_16)) (reg15 _ _ ((prepare_read (by decide)).trans p126_15))).1
    have test126 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test126] at run126
    let m278 := redirect c.base 126 278 m126
    obtain ⟨h126,l278⟩ := l126.taken (j:=278) e run126
    have r126 : Recorded c (event c.base 126) m126 m278 := h126.recorded rfl
    refine ⟨m278, (r125 (r126 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m126,m125,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m126,m125,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p125_13 : m125.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m125,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    have ex125 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 125 m125) _ (.Regidx 13) (.Regidx 16) .ADDI (c.a.q.event 0) 4072
      (reg13 _ _ ((prepare_read (by decide)).trans p125_13)) (put16 _ _)
    have sub125 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4072 = a - 24#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4072#12) = -24#64 from rfl)
    rw [sub125] at ex125
    let m126 := advanceRegister c.base 125 m125 .x16 ((c.a.q.event 0 - 24#64))
    obtain ⟨h125,l126⟩ := l125.writeReg (j:=126) e .x16 ((c.a.q.event 0 - 24#64)) rfl (by decide) rfl ex125
    have r125 : Recorded c (event c.base 125) m125 m126 := h125.recorded rfl
    have p126_16 : m126.regs.get? .x16 = some ((c.a.q.event 0 - 24#64)) := by
      simp (disch := decide) only [m126,m125,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p126_15 : m126.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m126,m125,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run126 := (stepBranch (j:=278) (k:=127) e l126 608
      (.Regidx 16) (.Regidx 15) .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p126_16)) (reg15 _ _ ((prepare_read (by decide)).trans p126_15))).1
    have test126 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((c.a.q.event 0 - 24#64)) (c.a.q.event 16) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test126] at run126
    let m127 := proceed c.base 126 m126
    obtain ⟨h126,l127⟩ := l126.fall (j:=127) e rfl run126
    have r126 : Recorded c (event c.base 126) m126 m127 := h126.recorded rfl
    refine ⟨m127, (r125 (r126 (.done _))), h.fixed.update l127.stable ?_ l127.loaded rfl, l127.pc, ?_⟩
    · simp (disch := decide) only [m127,m126,m125,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs103,m127,m126,m125,advance_known,advance_other,store_other,redirected,proceeded,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock103 (e : Boundary c p s) : Advances c p s (.g103) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 127) := h.pc
  have _regs : True := h.values
  let m127 := t
  have l127 : Live c p s m127 127 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 127 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 127 280 m127
  obtain ⟨h127,l280⟩ := stepJump (j:=280) e l127 612 rfl rfl
  have r127 : Recorded c (event c.base 127) m127 m280 := h127.recorded rfl
  refine ⟨m280, (r127 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m127,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m127,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock105 (e : Boundary c p s) : Advances c p s (.g105) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 128) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m128 := t
  have l128 : Live c p s m128 128 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 128 none, event c.base 129 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 15#64 then .g123 else .g106)
  split
  · rename_i hb
    have ex128 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 128 m128) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 15
      rfl (put5 _ _)
    let m129 := advanceRegister c.base 128 m128 .x5 (15#64)
    obtain ⟨h128,l129⟩ := l128.writeReg (j:=129) e .x5 (15#64) rfl (by decide) rfl ex128
    have r128 : Recorded c (event c.base 128) m128 m129 := h128.recorded rfl
    have p129_14 : m129.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m129,m128,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p129_5 : m129.regs.get? .x5 = some (15#64) := by
      simp (disch := decide) only [m129,m128,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run129 := (stepBranch (j:=151) (k:=130) e l129 88
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (15#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p129_14)) (reg5 _ _ ((prepare_read (by decide)).trans p129_5))).1
    have test129 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (15#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test129] at run129
    let m151 := redirect c.base 129 151 m129
    obtain ⟨h129,l151⟩ := l129.taken (j:=151) e run129
    have r129 : Recorded c (event c.base 129) m129 m151 := h129.recorded rfl
    refine ⟨m151, (r128 (r129 (.done _))), h.fixed.update l151.stable ?_ l151.loaded rfl, l151.pc, ?_⟩
    · simp (disch := decide) only [m151,m129,m128,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs123,m151,m129,m128,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex128 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 128 m128) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 15
      rfl (put5 _ _)
    let m129 := advanceRegister c.base 128 m128 .x5 (15#64)
    obtain ⟨h128,l129⟩ := l128.writeReg (j:=129) e .x5 (15#64) rfl (by decide) rfl ex128
    have r128 : Recorded c (event c.base 128) m128 m129 := h128.recorded rfl
    have p129_14 : m129.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m129,m128,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p129_5 : m129.regs.get? .x5 = some (15#64) := by
      simp (disch := decide) only [m129,m128,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run129 := (stepBranch (j:=151) (k:=130) e l129 88
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (15#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p129_14)) (reg5 _ _ ((prepare_read (by decide)).trans p129_5))).1
    have test129 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (15#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test129] at run129
    let m130 := proceed c.base 129 m129
    obtain ⟨h129,l130⟩ := l129.fall (j:=130) e rfl run129
    have r129 : Recorded c (event c.base 129) m129 m130 := h129.recorded rfl
    refine ⟨m130, (r128 (r129 (.done _))), h.fixed.update l130.stable ?_ l130.loaded rfl, l130.pc, ?_⟩
    · simp (disch := decide) only [m130,m129,m128,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs106,m130,m129,m128,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock106 (e : Boundary c p s) : Advances c p s (.g106) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 130) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m130 := t
  have l130 : Live c p s m130 130 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 130 none, event c.base 131 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 72#64 then .bad else .g107)
  split
  · rename_i hb
    have ex130 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 130 m130) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 72
      rfl (put5 _ _)
    let m131 := advanceRegister c.base 130 m130 .x5 (72#64)
    obtain ⟨h130,l131⟩ := l130.writeReg (j:=131) e .x5 (72#64) rfl (by decide) rfl ex130
    have r130 : Recorded c (event c.base 130) m130 m131 := h130.recorded rfl
    have p131_13 : m131.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m131,m130,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p131_5 : m131.regs.get? .x5 = some (72#64) := by
      simp (disch := decide) only [m131,m130,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run131 := (stepBranch (j:=278) (k:=132) e l131 588
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (72#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p131_13)) (reg5 _ _ ((prepare_read (by decide)).trans p131_5))).1
    have test131 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (72#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test131] at run131
    let m278 := redirect c.base 131 278 m131
    obtain ⟨h131,l278⟩ := l131.taken (j:=278) e run131
    have r131 : Recorded c (event c.base 131) m131 m278 := h131.recorded rfl
    refine ⟨m278, (r130 (r131 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m131,m130,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m131,m130,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex130 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 130 m130) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 72
      rfl (put5 _ _)
    let m131 := advanceRegister c.base 130 m130 .x5 (72#64)
    obtain ⟨h130,l131⟩ := l130.writeReg (j:=131) e .x5 (72#64) rfl (by decide) rfl ex130
    have r130 : Recorded c (event c.base 130) m130 m131 := h130.recorded rfl
    have p131_13 : m131.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m131,m130,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p131_5 : m131.regs.get? .x5 = some (72#64) := by
      simp (disch := decide) only [m131,m130,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run131 := (stepBranch (j:=278) (k:=132) e l131 588
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (72#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p131_13)) (reg5 _ _ ((prepare_read (by decide)).trans p131_5))).1
    have test131 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (72#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test131] at run131
    let m132 := proceed c.base 131 m131
    obtain ⟨h131,l132⟩ := l131.fall (j:=132) e rfl run131
    have r131 : Recorded c (event c.base 131) m131 m132 := h131.recorded rfl
    refine ⟨m132, (r130 (r131 (.done _))), h.fixed.update l132.stable ?_ l132.loaded rfl, l132.pc, ?_⟩
    · simp (disch := decide) only [m132,m131,m130,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs107,m132,m131,m130,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock107 (e : Boundary c p s) : Advances c p s (.g107) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 132) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m132 := t
  have l132 : Live c p s m132 132 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 132 (some (c.a.input + word 16,8)), event c.base 133 none, event c.base 134 none] u ∧ AtGate c p s x u (if c.a.q.event 16 < 1#64 then .bad else .g109)
  split
  · rename_i hb
    have p132_10 : m132.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m132,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok132 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value132 : loadWord p m132 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns107_107  _seen _safe
    let m133 := advanceRegister c.base 132 m132 .x15 (c.a.q.event 16)
    obtain ⟨h132,l133⟩ := l132.load (j:=133) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok132 (e.readAligned _ _ ok132) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p132_10)) value132 put15 rfl (by decide) rfl
    have r132 : Recorded c (event c.base 132 (some (c.a.input+16,8))) m132 m133 := by
      apply h132.recorded
      change event c.base 132 ((m132.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p132_10]; rfl
    have ex133 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 133 m133) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m134 := advanceRegister c.base 133 m133 .x5 (1#64)
    obtain ⟨h133,l134⟩ := l133.writeReg (j:=134) e .x5 (1#64) rfl (by decide) rfl ex133
    have r133 : Recorded c (event c.base 133) m133 m134 := h133.recorded rfl
    have p134_15 : m134.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m134,m133,m132,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p134_5 : m134.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m134,m133,m132,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run134 := (stepBranch (j:=278) (k:=135) e l134 576
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 16) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p134_15)) (reg5 _ _ ((prepare_read (by decide)).trans p134_5))).1
    have test134 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 16) (1#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test134] at run134
    let m278 := redirect c.base 134 278 m134
    obtain ⟨h134,l278⟩ := l134.taken (j:=278) e run134
    have r134 : Recorded c (event c.base 134) m134 m278 := h134.recorded rfl
    refine ⟨m278, (r132 (r133 (r134 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m134,m133,m132,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m134,m133,m132,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p132_10 : m132.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m132,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    have ok132 : c.access (c.a.input+16) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨16, _safe, by decide, rfl⟩))⟩)
    have value132 : loadWord p m132 (c.a.input+16) = c.a.q.event 16 := by
      exact h.fixed.inputs.owns107_107  _seen _safe
    let m133 := advanceRegister c.base 132 m132 .x15 (c.a.q.event 16)
    obtain ⟨h132,l133⟩ := l132.load (j:=133) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.event 16) e
      (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok132 (e.readAligned _ _ ok132) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p132_10)) value132 put15 rfl (by decide) rfl
    have r132 : Recorded c (event c.base 132 (some (c.a.input+16,8))) m132 m133 := by
      apply h132.recorded
      change event c.base 132 ((m132.regs.get? .x10).map fun a => (a+16#64,8)) = _
      rw [p132_10]; rfl
    have ex133 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 133 m133) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
      rfl (put5 _ _)
    let m134 := advanceRegister c.base 133 m133 .x5 (1#64)
    obtain ⟨h133,l134⟩ := l133.writeReg (j:=134) e .x5 (1#64) rfl (by decide) rfl ex133
    have r133 : Recorded c (event c.base 133) m133 m134 := h133.recorded rfl
    have p134_15 : m134.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m134,m133,m132,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p134_5 : m134.regs.get? .x5 = some (1#64) := by
      simp (disch := decide) only [m134,m133,m132,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run134 := (stepBranch (j:=278) (k:=135) e l134 576
      (.Regidx 15) (.Regidx 5) .BLTU (c.a.q.event 16) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p134_15)) (reg5 _ _ ((prepare_read (by decide)).trans p134_5))).1
    have test134 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 16) (1#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test134] at run134
    let m135 := proceed c.base 134 m134
    obtain ⟨h134,l135⟩ := l134.fall (j:=135) e rfl run134
    have r134 : Recorded c (event c.base 134) m134 m135 := h134.recorded rfl
    refine ⟨m135, (r132 (r133 (r134 (.done _)))), h.fixed.update l135.stable ?_ l135.loaded rfl, l135.pc, ?_⟩
    · simp (disch := decide) only [m135,m134,m133,m132,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs109,m135,m134,m133,m132,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock109 (e : Boundary c p s) : Advances c p s (.g109) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 135) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rv⟩
  let m135 := t
  have l135 : Live c p s m135 135 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 135 none, event c.base 136 none] u ∧ AtGate c p s x u (if c.a.q.event 16 ≥ 33#64 then .bad else .g110)
  split
  · rename_i hb
    have ex135 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 135 m135) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 33
      rfl (put5 _ _)
    let m136 := advanceRegister c.base 135 m135 .x5 (33#64)
    obtain ⟨h135,l136⟩ := l135.writeReg (j:=136) e .x5 (33#64) rfl (by decide) rfl ex135
    have r135 : Recorded c (event c.base 135) m135 m136 := h135.recorded rfl
    have p136_15 : m136.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m136,m135,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p136_5 : m136.regs.get? .x5 = some (33#64) := by
      simp (disch := decide) only [m136,m135,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run136 := (stepBranch (j:=278) (k:=137) e l136 568
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (33#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p136_15)) (reg5 _ _ ((prepare_read (by decide)).trans p136_5))).1
    have test136 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (33#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test136] at run136
    let m278 := redirect c.base 136 278 m136
    obtain ⟨h136,l278⟩ := l136.taken (j:=278) e run136
    have r136 : Recorded c (event c.base 136) m136 m278 := h136.recorded rfl
    refine ⟨m278, (r135 (r136 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m136,m135,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m136,m135,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex135 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 135 m135) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 33
      rfl (put5 _ _)
    let m136 := advanceRegister c.base 135 m135 .x5 (33#64)
    obtain ⟨h135,l136⟩ := l135.writeReg (j:=136) e .x5 (33#64) rfl (by decide) rfl ex135
    have r135 : Recorded c (event c.base 135) m135 m136 := h135.recorded rfl
    have p136_15 : m136.regs.get? .x15 = some (c.a.q.event 16) := by
      simp (disch := decide) only [m136,m135,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p136_5 : m136.regs.get? .x5 = some (33#64) := by
      simp (disch := decide) only [m136,m135,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run136 := (stepBranch (j:=278) (k:=137) e l136 568
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 16) (33#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p136_15)) (reg5 _ _ ((prepare_read (by decide)).trans p136_5))).1
    have test136 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 16) (33#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test136] at run136
    let m137 := proceed c.base 136 m136
    obtain ⟨h136,l137⟩ := l136.fall (j:=137) e rfl run136
    have r136 : Recorded c (event c.base 136) m136 m137 := h136.recorded rfl
    refine ⟨m137, (r135 (r136 (.done _))), h.fixed.update l137.stable ?_ l137.loaded rfl, l137.pc, ?_⟩
    · simp (disch := decide) only [m137,m136,m135,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack]
    simp (disch := decide) only [regs110,m137,m136,m135,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
