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

theorem advanceBlock33 (e : Boundary c p s) : Advances c p s (.g33) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 44) := h.pc
  have _regs : t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  have rsz := _regs
  let m44 := t
  have l44 : Live c p s m44 44 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 44 none, event c.base 45 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 32#64 then .bad else .g34)
  split
  · rename_i hb
    have ex44 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 44 m44) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m45 := advanceRegister c.base 44 m44 .x5 (32#64)
    obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x5 (32#64) rfl (by decide) rfl ex44
    have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
    have p45_13 : m45.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m45,m44,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p45_5 : m45.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m45,m44,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run45 := (stepBranch (j:=278) (k:=46) e l45 932
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p45_13)) (reg5 _ _ ((prepare_read (by decide)).trans p45_5))).1
    have test45 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test45] at run45
    let m278 := redirect c.base 45 278 m45
    obtain ⟨h45,l278⟩ := l45.taken (j:=278) e run45
    have r45 : Recorded c (event c.base 45) m45 m278 := h45.recorded rfl
    refine ⟨m278, (r44 (r45 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex44 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 44 m44) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 32
      rfl (put5 _ _)
    let m45 := advanceRegister c.base 44 m44 .x5 (32#64)
    obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x5 (32#64) rfl (by decide) rfl ex44
    have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
    have p45_13 : m45.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m45,m44,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p45_5 : m45.regs.get? .x5 = some (32#64) := by
      simp (disch := decide) only [m45,m44,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run45 := (stepBranch (j:=278) (k:=46) e l45 932
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (32#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p45_13)) (reg5 _ _ ((prepare_read (by decide)).trans p45_5))).1
    have test45 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (32#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test45] at run45
    let m46 := proceed c.base 45 m45
    obtain ⟨h45,l46⟩ := l45.fall (j:=46) e rfl run45
    have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
    refine ⟨m46, (r44 (r45 (.done _))), h.fixed.update l46.stable ?_ l46.loaded rfl, l46.pc, ?_⟩
    · simp (disch := decide) only [m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack]
    simp (disch := decide) only [regs34,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock34 (e : Boundary c p s) : Advances c p s (.g34) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 46) := h.pc
  have _regs : True := h.values
  let m46 := t
  have l46 : Live c p s m46 46 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 46 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 46 280 m46
  obtain ⟨h46,l280⟩ := stepJump (j:=280) e l46 936 rfl rfl
  have r46 : Recorded c (event c.base 46) m46 m280 := h46.recorded rfl
  refine ⟨m280, (r46 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m46,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m46,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock36 (e : Boundary c p s) : Advances c p s (.g36) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 47) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m47 := t
  have l47 : Live c p s m47 47 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 47 none, event c.base 48 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 7#64 then .g48 else .g37)
  split
  · rename_i hb
    have ex47 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 47 m47) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
      rfl (put5 _ _)
    let m48 := advanceRegister c.base 47 m47 .x5 (7#64)
    obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x5 (7#64) rfl (by decide) rfl ex47
    have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
    have p48_14 : m48.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m48,m47,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p48_5 : m48.regs.get? .x5 = some (7#64) := by
      simp (disch := decide) only [m48,m47,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run48 := (stepBranch (j:=61) (k:=49) e l48 52
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (7#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p48_14)) (reg5 _ _ ((prepare_read (by decide)).trans p48_5))).1
    have test48 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (7#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test48] at run48
    let m61 := redirect c.base 48 61 m48
    obtain ⟨h48,l61⟩ := l48.taken (j:=61) e run48
    have r48 : Recorded c (event c.base 48) m48 m61 := h48.recorded rfl
    refine ⟨m61, (r47 (r48 (.done _))), h.fixed.update l61.stable ?_ l61.loaded rfl, l61.pc, ?_⟩
    · simp (disch := decide) only [m61,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs48,m61,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex47 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 47 m47) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 7
      rfl (put5 _ _)
    let m48 := advanceRegister c.base 47 m47 .x5 (7#64)
    obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x5 (7#64) rfl (by decide) rfl ex47
    have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
    have p48_14 : m48.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m48,m47,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p48_5 : m48.regs.get? .x5 = some (7#64) := by
      simp (disch := decide) only [m48,m47,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run48 := (stepBranch (j:=61) (k:=49) e l48 52
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (7#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p48_14)) (reg5 _ _ ((prepare_read (by decide)).trans p48_5))).1
    have test48 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (7#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test48] at run48
    let m49 := proceed c.base 48 m48
    obtain ⟨h48,l49⟩ := l48.fall (j:=49) e rfl run48
    have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
    refine ⟨m49, (r47 (r48 (.done _))), h.fixed.update l49.stable ?_ l49.loaded rfl, l49.pc, ?_⟩
    · simp (disch := decide) only [m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs37,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock37 (e : Boundary c p s) : Advances c p s (.g37) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 49) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) := h.values
  rcases _regs with ⟨rev,rstate,rsz⟩
  let m49 := t
  have l49 : Live c p s m49 49 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 49 none, event c.base 50 none] u ∧ AtGate c p s x u (if c.a.q.event 0 < 128#64 then .bad else .g38)
  split
  · rename_i hb
    have ex49 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 49 m49) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 128
      rfl (put5 _ _)
    let m50 := advanceRegister c.base 49 m49 .x5 (128#64)
    obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x5 (128#64) rfl (by decide) rfl ex49
    have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
    have p50_13 : m50.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m50,m49,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p50_5 : m50.regs.get? .x5 = some (128#64) := by
      simp (disch := decide) only [m50,m49,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run50 := (stepBranch (j:=278) (k:=51) e l50 912
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (128#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p50_13)) (reg5 _ _ ((prepare_read (by decide)).trans p50_5))).1
    have test50 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (128#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test50] at run50
    let m278 := redirect c.base 50 278 m50
    obtain ⟨h50,l278⟩ := l50.taken (j:=278) e run50
    have r50 : Recorded c (event c.base 50) m50 m278 := h50.recorded rfl
    refine ⟨m278, (r49 (r50 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex49 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 49 m49) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 128
      rfl (put5 _ _)
    let m50 := advanceRegister c.base 49 m49 .x5 (128#64)
    obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x5 (128#64) rfl (by decide) rfl ex49
    have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
    have p50_13 : m50.regs.get? .x13 = some (c.a.q.event 0) := by
      simp (disch := decide) only [m50,m49,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p50_5 : m50.regs.get? .x5 = some (128#64) := by
      simp (disch := decide) only [m50,m49,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run50 := (stepBranch (j:=278) (k:=51) e l50 912
      (.Regidx 13) (.Regidx 5) .BLTU (c.a.q.event 0) (128#64) rfl rfl rfl (reg13 _ _ ((prepare_read (by decide)).trans p50_13)) (reg5 _ _ ((prepare_read (by decide)).trans p50_5))).1
    have test50 : BehaviourPenalty.RISCV64.branchTaken .BLTU (c.a.q.event 0) (128#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test50] at run50
    let m51 := proceed c.base 50 m50
    obtain ⟨h50,l51⟩ := l50.fall (j:=51) e rfl run50
    have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
    refine ⟨m51, (r49 (r50 (.done _))), h.fixed.update l51.stable ?_ l51.loaded rfl, l51.pc, ?_⟩
    · simp (disch := decide) only [m51,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack]
    simp (disch := decide) only [regs38,m51,m50,m49,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock38 (e : Boundary c p s) : Advances c p s (.g38) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 51) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) := h.values
  rcases _regs with ⟨rev,rstate⟩
  let m51 := t
  have l51 : Live c p s m51 51 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 51 (some (c.a.input + word 56,8)), event c.base 52 none, event c.base 53 none] u ∧ AtGate c p s x u (if c.a.q.event 56 ≥ 49#64 then .bad else .g40)
  split
  · rename_i hb
    have p51_10 : m51.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m51,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    have ok51 : c.access (c.a.input+56) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨56, _safe, by decide, rfl⟩))⟩)
    have value51 : loadWord p m51 (c.a.input+56) = c.a.q.event 56 := by
      exact h.fixed.inputs.owns38_38  _seen _safe
    let m52 := advanceRegister c.base 51 m51 .x15 (c.a.q.event 56)
    obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.a.input) (a:=c.a.input+56) (word:=c.a.q.event 56) e
      (.Regidx 10) (.Regidx 15) 56 .x15 id rfl ok51 (e.readAligned _ _ ok51) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p51_10)) value51 put15 rfl (by decide) rfl
    have r51 : Recorded c (event c.base 51 (some (c.a.input+56,8))) m51 m52 := by
      apply h51.recorded
      change event c.base 51 ((m51.regs.get? .x10).map fun a => (a+56#64,8)) = _
      rw [p51_10]; rfl
    have ex52 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 52 m52) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 49
      rfl (put5 _ _)
    let m53 := advanceRegister c.base 52 m52 .x5 (49#64)
    obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x5 (49#64) rfl (by decide) rfl ex52
    have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
    have p53_15 : m53.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m53,m52,m51,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p53_5 : m53.regs.get? .x5 = some (49#64) := by
      simp (disch := decide) only [m53,m52,m51,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run53 := (stepBranch (j:=278) (k:=54) e l53 900
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 56) (49#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p53_15)) (reg5 _ _ ((prepare_read (by decide)).trans p53_5))).1
    have test53 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 56) (49#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test53] at run53
    let m278 := redirect c.base 53 278 m53
    obtain ⟨h53,l278⟩ := l53.taken (j:=278) e run53
    have r53 : Recorded c (event c.base 53) m53 m278 := h53.recorded rfl
    refine ⟨m278, (r51 (r52 (r53 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m53,m52,m51,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m53,m52,m51,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p51_10 : m51.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m51,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    have ok51 : c.access (c.a.input+56) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨56, _safe, by decide, rfl⟩))⟩)
    have value51 : loadWord p m51 (c.a.input+56) = c.a.q.event 56 := by
      exact h.fixed.inputs.owns38_38  _seen _safe
    let m52 := advanceRegister c.base 51 m51 .x15 (c.a.q.event 56)
    obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.a.input) (a:=c.a.input+56) (word:=c.a.q.event 56) e
      (.Regidx 10) (.Regidx 15) 56 .x15 id rfl ok51 (e.readAligned _ _ ok51) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p51_10)) value51 put15 rfl (by decide) rfl
    have r51 : Recorded c (event c.base 51 (some (c.a.input+56,8))) m51 m52 := by
      apply h51.recorded
      change event c.base 51 ((m51.regs.get? .x10).map fun a => (a+56#64,8)) = _
      rw [p51_10]; rfl
    have ex52 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 52 m52) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 49
      rfl (put5 _ _)
    let m53 := advanceRegister c.base 52 m52 .x5 (49#64)
    obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x5 (49#64) rfl (by decide) rfl ex52
    have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
    have p53_15 : m53.regs.get? .x15 = some (c.a.q.event 56) := by
      simp (disch := decide) only [m53,m52,m51,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p53_5 : m53.regs.get? .x5 = some (49#64) := by
      simp (disch := decide) only [m53,m52,m51,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run53 := (stepBranch (j:=278) (k:=54) e l53 900
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 56) (49#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p53_15)) (reg5 _ _ ((prepare_read (by decide)).trans p53_5))).1
    have test53 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 56) (49#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test53] at run53
    let m54 := proceed c.base 53 m53
    obtain ⟨h53,l54⟩ := l53.fall (j:=54) e rfl run53
    have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
    refine ⟨m54, (r51 (r52 (r53 (.done _)))), h.fixed.update l54.stable ?_ l54.loaded rfl, l54.pc, ?_⟩
    · simp (disch := decide) only [m54,m53,m52,m51,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    simp (disch := decide) only [regs40,m54,m53,m52,m51,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock40 (e : Boundary c p s) : Advances c p s (.g40) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 54) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) := h.values
  rcases _regs with ⟨rev,rstate⟩
  let m54 := t
  have l54 : Live c p s m54 54 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 54 (some (c.a.input + word 112,8)), event c.base 55 none, event c.base 56 none] u ∧ AtGate c p s x u (if c.a.q.event 112 ≥ 2#64 then .bad else .g42)
  split
  · rename_i hb
    have p54_10 : m54.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m54,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    have ok54 : c.access (c.a.input+112) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨112, _safe, by decide, rfl⟩))⟩)
    have value54 : loadWord p m54 (c.a.input+112) = c.a.q.event 112 := by
      exact h.fixed.inputs.owns40_40  _seen _safe
    let m55 := advanceRegister c.base 54 m54 .x15 (c.a.q.event 112)
    obtain ⟨h54,l55⟩ := l54.load (j:=55) (ptr:=c.a.input) (a:=c.a.input+112) (word:=c.a.q.event 112) e
      (.Regidx 10) (.Regidx 15) 112 .x15 id rfl ok54 (e.readAligned _ _ ok54) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p54_10)) value54 put15 rfl (by decide) rfl
    have r54 : Recorded c (event c.base 54 (some (c.a.input+112,8))) m54 m55 := by
      apply h54.recorded
      change event c.base 54 ((m54.regs.get? .x10).map fun a => (a+112#64,8)) = _
      rw [p54_10]; rfl
    have ex55 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 55 m55) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
      rfl (put5 _ _)
    let m56 := advanceRegister c.base 55 m55 .x5 (2#64)
    obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x5 (2#64) rfl (by decide) rfl ex55
    have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
    have p56_15 : m56.regs.get? .x15 = some (c.a.q.event 112) := by
      simp (disch := decide) only [m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p56_5 : m56.regs.get? .x5 = some (2#64) := by
      simp (disch := decide) only [m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run56 := (stepBranch (j:=278) (k:=57) e l56 888
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 112) (2#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p56_15)) (reg5 _ _ ((prepare_read (by decide)).trans p56_5))).1
    have test56 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 112) (2#64) = true := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test56] at run56
    let m278 := redirect c.base 56 278 m56
    obtain ⟨h56,l278⟩ := l56.taken (j:=278) e run56
    have r56 : Recorded c (event c.base 56) m56 m278 := h56.recorded rfl
    refine ⟨m278, (r54 (r55 (r56 (.done _)))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p54_10 : m54.regs.get? .x10 = some (c.a.input) := by
      simp (disch := decide) only [m54,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    have ok54 : c.access (c.a.input+112) 8 := (.inl ⟨rfl, .inr (.inr (.inl ⟨112, _safe, by decide, rfl⟩))⟩)
    have value54 : loadWord p m54 (c.a.input+112) = c.a.q.event 112 := by
      exact h.fixed.inputs.owns40_40  _seen _safe
    let m55 := advanceRegister c.base 54 m54 .x15 (c.a.q.event 112)
    obtain ⟨h54,l55⟩ := l54.load (j:=55) (ptr:=c.a.input) (a:=c.a.input+112) (word:=c.a.q.event 112) e
      (.Regidx 10) (.Regidx 15) 112 .x15 id rfl ok54 (e.readAligned _ _ ok54) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans p54_10)) value54 put15 rfl (by decide) rfl
    have r54 : Recorded c (event c.base 54 (some (c.a.input+112,8))) m54 m55 := by
      apply h54.recorded
      change event c.base 54 ((m54.regs.get? .x10).map fun a => (a+112#64,8)) = _
      rw [p54_10]; rfl
    have ex55 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 55 m55) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
      rfl (put5 _ _)
    let m56 := advanceRegister c.base 55 m55 .x5 (2#64)
    obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x5 (2#64) rfl (by decide) rfl ex55
    have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
    have p56_15 : m56.regs.get? .x15 = some (c.a.q.event 112) := by
      simp (disch := decide) only [m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p56_5 : m56.regs.get? .x5 = some (2#64) := by
      simp (disch := decide) only [m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run56 := (stepBranch (j:=278) (k:=57) e l56 888
      (.Regidx 15) (.Regidx 5) .BGEU (c.a.q.event 112) (2#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p56_15)) (reg5 _ _ ((prepare_read (by decide)).trans p56_5))).1
    have test56 : BehaviourPenalty.RISCV64.branchTaken .BGEU (c.a.q.event 112) (2#64) = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq,Int.ofNat_eq_natCast,Int.ofNat_lt,Int.ofNat_le,decide_eq_true_eq, decide_eq_false_iff_not,BitVec.toNat_ofNat] at hb ⊢ <;> omega
    rw [test56] at run56
    let m57 := proceed c.base 56 m56
    obtain ⟨h56,l57⟩ := l56.fall (j:=57) e rfl run56
    have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
    refine ⟨m57, (r54 (r55 (r56 (.done _)))), h.fixed.update l57.stable ?_ l57.loaded rfl, l57.pc, ?_⟩
    · simp (disch := decide) only [m57,m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    simp (disch := decide) only [regs42,m57,m56,m55,m54,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock42 (e : Boundary c p s) : Advances c p s (.g42) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 57) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.event 112) := h.values
  rcases _regs with ⟨rev,rstate,rv⟩
  let m57 := t
  have l57 : Live c p s m57 57 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 57 none] u ∧ AtGate c p s x u (if c.a.q.event 112 = 0#64 then .g46 else .g43)
  split
  · rename_i hb
    have p57_15 : m57.regs.get? .x15 = some (c.a.q.event 112) := by
      simp (disch := decide) only [m57,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run57 := (stepBranch (j:=60) (k:=58) e l57 12
      (.Regidx 15) (.Regidx 0) .BEQ (c.a.q.event 112) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p57_15)) rfl).1
    have test57 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.a.q.event 112) (0#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test57] at run57
    let m60 := redirect c.base 57 60 m57
    obtain ⟨h57,l60⟩ := l57.taken (j:=60) e run57
    have r57 : Recorded c (event c.base 57) m57 m60 := h57.recorded rfl
    refine ⟨m60, (r57 (.done _)), h.fixed.update l60.stable ?_ l60.loaded rfl, l60.pc, ?_⟩
    · simp (disch := decide) only [m60,m57,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack]
    simp (disch := decide) only [regs46,m60,m57,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p57_15 : m57.regs.get? .x15 = some (c.a.q.event 112) := by
      simp (disch := decide) only [m57,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run57 := (stepBranch (j:=60) (k:=58) e l57 12
      (.Regidx 15) (.Regidx 0) .BEQ (c.a.q.event 112) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p57_15)) rfl).1
    have test57 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.a.q.event 112) (0#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test57] at run57
    let m58 := proceed c.base 57 m57
    obtain ⟨h57,l58⟩ := l57.fall (j:=58) e rfl run57
    have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
    refine ⟨m58, (r57 (.done _)), h.fixed.update l58.stable ?_ l58.loaded rfl, l58.pc, ?_⟩
    · simp (disch := decide) only [m58,m57,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack]
    simp (disch := decide) only [regs43,m58,m57,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rv,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock43 (e : Boundary c p s) : Advances c p s (.g43) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 58) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) := h.values
  rcases _regs with ⟨rev,rstate⟩
  let m58 := t
  have l58 : Live c p s m58 58 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 58 (some (c.a.state + word 1520,8)), event c.base 59 none] u ∧ AtGate c p s x u (if c.a.q.state 1520 = 0#64 then .bad else .g46)
  split
  · rename_i hb
    have p58_12 : m58.regs.get? .x12 = some (c.a.state) := by
      simp (disch := decide) only [m58,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    have ok58 : c.access (c.a.state+1520) 8 := (.inl ⟨rfl, .inr (.inr (.inr ⟨1520, by decide, by decide, rfl⟩))⟩)
    have value58 : loadWord p m58 (c.a.state+1520) = c.a.q.state 1520 := by
      exact h.fixed.inputs.owns43_43  _seen _safe
    let m59 := advanceRegister c.base 58 m58 .x15 (c.a.q.state 1520)
    obtain ⟨h58,l59⟩ := l58.load (j:=59) (ptr:=c.a.state) (a:=c.a.state+1520) (word:=c.a.q.state 1520) e
      (.Regidx 12) (.Regidx 15) 1520 .x15 id rfl ok58 (e.readAligned _ _ ok58) rfl
      (reg12 _ _ ((prepare_read (by decide)).trans p58_12)) value58 put15 rfl (by decide) rfl
    have r58 : Recorded c (event c.base 58 (some (c.a.state+1520,8))) m58 m59 := by
      apply h58.recorded
      change event c.base 58 ((m58.regs.get? .x12).map fun a => (a+1520#64,8)) = _
      rw [p58_12]; rfl
    have p59_15 : m59.regs.get? .x15 = some (c.a.q.state 1520) := by
      simp (disch := decide) only [m59,m58,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run59 := (stepBranch (j:=278) (k:=60) e l59 876
      (.Regidx 15) (.Regidx 0) .BEQ (c.a.q.state 1520) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p59_15)) rfl).1
    have test59 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.a.q.state 1520) (0#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test59] at run59
    let m278 := redirect c.base 59 278 m59
    obtain ⟨h59,l278⟩ := l59.taken (j:=278) e run59
    have r59 : Recorded c (event c.base 59) m59 m278 := h59.recorded rfl
    refine ⟨m278, (r58 (r59 (.done _))), h.fixed.update l278.stable ?_ l278.loaded rfl, l278.pc, ?_⟩
    · simp (disch := decide) only [m278,m59,m58,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    simp (disch := decide) only [regs221,m278,m59,m58,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p58_12 : m58.regs.get? .x12 = some (c.a.state) := by
      simp (disch := decide) only [m58,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    have ok58 : c.access (c.a.state+1520) 8 := (.inl ⟨rfl, .inr (.inr (.inr ⟨1520, by decide, by decide, rfl⟩))⟩)
    have value58 : loadWord p m58 (c.a.state+1520) = c.a.q.state 1520 := by
      exact h.fixed.inputs.owns43_43  _seen _safe
    let m59 := advanceRegister c.base 58 m58 .x15 (c.a.q.state 1520)
    obtain ⟨h58,l59⟩ := l58.load (j:=59) (ptr:=c.a.state) (a:=c.a.state+1520) (word:=c.a.q.state 1520) e
      (.Regidx 12) (.Regidx 15) 1520 .x15 id rfl ok58 (e.readAligned _ _ ok58) rfl
      (reg12 _ _ ((prepare_read (by decide)).trans p58_12)) value58 put15 rfl (by decide) rfl
    have r58 : Recorded c (event c.base 58 (some (c.a.state+1520,8))) m58 m59 := by
      apply h58.recorded
      change event c.base 58 ((m58.regs.get? .x12).map fun a => (a+1520#64,8)) = _
      rw [p58_12]; rfl
    have p59_15 : m59.regs.get? .x15 = some (c.a.q.state 1520) := by
      simp (disch := decide) only [m59,m58,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run59 := (stepBranch (j:=278) (k:=60) e l59 876
      (.Regidx 15) (.Regidx 0) .BEQ (c.a.q.state 1520) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p59_15)) rfl).1
    have test59 : BehaviourPenalty.RISCV64.branchTaken .BEQ (c.a.q.state 1520) (0#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test59] at run59
    let m60 := proceed c.base 59 m59
    obtain ⟨h59,l60⟩ := l59.fall (j:=60) e rfl run59
    have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
    refine ⟨m60, (r58 (r59 (.done _))), h.fixed.update l60.stable ?_ l60.loaded rfl, l60.pc, ?_⟩
    · simp (disch := decide) only [m60,m59,m58,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack]
    simp (disch := decide) only [regs46,m60,m59,m58,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock46 (e : Boundary c p s) : Advances c p s (.g46) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 60) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) := h.values
  have rev := _regs
  let m60 := t
  have l60 : Live c p s m60 60 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 60 none] u ∧ AtGate c p s x u (.address)
  let m282 := redirect c.base 60 282 m60
  obtain ⟨h60,l282⟩ := stepJump (j:=282) e l60 888 rfl rfl
  have r60 : Recorded c (event c.base 60) m60 m282 := h60.recorded rfl
  refine ⟨m282, (r60 (.done _)), h.fixed.update l282.stable ?_ l282.loaded rfl, l282.pc, ?_⟩
  · simp (disch := decide) only [m282,m60,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack]
  simp (disch := decide) only [regs227,m282,m60,advance_known,advance_other,store_other,redirected,proceeded,rev,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock48 (e : Boundary c p s) : Advances c p s (.g48) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 61) := h.pc
  have _regs : t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8) := h.values
  rcases _regs with ⟨rev,rstate,rsz,rkind⟩
  let m61 := t
  have l61 : Live c p s m61 61 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 61 none, event c.base 62 none] u ∧ AtGate c p s x u (if c.a.q.event 8 ≠ 8#64 then .g51 else .g49)
  split
  · rename_i hb
    have ex61 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 61 m61) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 8
      rfl (put5 _ _)
    let m62 := advanceRegister c.base 61 m61 .x5 (8#64)
    obtain ⟨h61,l62⟩ := l61.writeReg (j:=62) e .x5 (8#64) rfl (by decide) rfl ex61
    have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
    have p62_14 : m62.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m62,m61,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p62_5 : m62.regs.get? .x5 = some (8#64) := by
      simp (disch := decide) only [m62,m61,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run62 := (stepBranch (j:=64) (k:=63) e l62 8
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (8#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p62_14)) (reg5 _ _ ((prepare_read (by decide)).trans p62_5))).1
    have test62 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (8#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test62] at run62
    let m64 := redirect c.base 62 64 m62
    obtain ⟨h62,l64⟩ := l62.taken (j:=64) e run62
    have r62 : Recorded c (event c.base 62) m62 m64 := h62.recorded rfl
    refine ⟨m64, (r61 (r62 (.done _))), h.fixed.update l64.stable ?_ l64.loaded rfl, l64.pc, ?_⟩
    · simp (disch := decide) only [m64,m62,m61,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs51,m64,m62,m61,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have ex61 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 61 m61) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 8
      rfl (put5 _ _)
    let m62 := advanceRegister c.base 61 m61 .x5 (8#64)
    obtain ⟨h61,l62⟩ := l61.writeReg (j:=62) e .x5 (8#64) rfl (by decide) rfl ex61
    have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
    have p62_14 : m62.regs.get? .x14 = some (c.a.q.event 8) := by
      simp (disch := decide) only [m62,m61,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have p62_5 : m62.regs.get? .x5 = some (8#64) := by
      simp (disch := decide) only [m62,m61,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run62 := (stepBranch (j:=64) (k:=63) e l62 8
      (.Regidx 14) (.Regidx 5) .BNE (c.a.q.event 8) (8#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p62_14)) (reg5 _ _ ((prepare_read (by decide)).trans p62_5))).1
    have test62 : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.event 8) (8#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test62] at run62
    let m63 := proceed c.base 62 m62
    obtain ⟨h62,l63⟩ := l62.fall (j:=63) e rfl run62
    have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
    refine ⟨m63, (r61 (r62 (.done _))), h.fixed.update l63.stable ?_ l63.loaded rfl, l63.pc, ?_⟩
    · simp (disch := decide) only [m63,m62,m61,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack]
    simp (disch := decide) only [regs49,m63,m62,m61,advance_known,advance_other,store_other,redirected,proceeded,rev,rstate,rsz,rkind,h.fixed.stack,and_self,eq_self_iff_true]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock49 (e : Boundary c p s) : Advances c p s (.g49) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 63) := h.pc
  have _regs : True := h.values
  let m63 := t
  have l63 : Live c p s m63 63 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 63 none] u ∧ AtGate c p s x u (.ok)
  let m280 := redirect c.base 63 280 m63
  obtain ⟨h63,l280⟩ := stepJump (j:=280) e l63 868 rfl rfl
  have r63 : Recorded c (event c.base 63) m63 m280 := h63.recorded rfl
  refine ⟨m280, (r63 (.done _)), h.fixed.update l280.stable ?_ l280.loaded rfl, l280.pc, ?_⟩
  · simp (disch := decide) only [m280,m63,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack]
  simp (disch := decide) only [regs224,m280,m63,advance_known,advance_other,store_other,redirected,proceeded,h.fixed.stack,and_self,eq_self_iff_true]
  all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
