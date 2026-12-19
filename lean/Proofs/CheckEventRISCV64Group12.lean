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

theorem advanceBlock67 (e : Boundary c p s) (off n pos len : Nat) : Advances c p s (.g67 off n pos len) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 86) := h.pc
  have _regs : t.regs.get? .x11 = some ((c.a.input + word pos)) ∧ t.regs.get? .x14 = some (word len) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off)) := h.values
  rcases _regs with ⟨rchar,rlen,rv,rroom,rcursor⟩
  let m86 := t
  have l86 : Live c p s m86 86 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 86 none, event c.base 87 none, event c.base 88 none] u ∧ AtGate c p s x u (if (word len - 1#64) ≠ 0#64 then .g65 off n (pos+1) (len-1) else .g70 off n)
  split
  · rename_i hb
    have p86_11 : m86.regs.get? .x11 = some ((c.a.input + word pos)) := by
      simp (disch := decide) only [m86,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack]
    have ex86 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 86 m86) _ (.Regidx 11) (.Regidx 11) .ADDI ((c.a.input + word pos)) 1
      (reg11 _ _ ((prepare_read (by decide)).trans p86_11)) (put11 _ _)
    let m87 := advanceRegister c.base 86 m86 .x11 (((c.a.input + word pos) + 1#64))
    obtain ⟨h86,l87⟩ := l86.writeReg (j:=87) e .x11 (((c.a.input + word pos) + 1#64)) rfl (by decide) rfl ex86
    have r86 : Recorded c (event c.base 86) m86 m87 := h86.recorded rfl
    have p87_14 : m87.regs.get? .x14 = some (word len) := by
      simp (disch := decide) only [m87,advance_known,advance_other,store_other,redirected,proceeded,m86,rchar,rlen,rv,rroom,rcursor,h.fixed.stack]
    have ex87 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 87 m87) _ (.Regidx 14) (.Regidx 14) .ADDI (word len) 4095
      (reg14 _ _ ((prepare_read (by decide)).trans p87_14)) (put14 _ _)
    have sub87 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4095#12) = -1#64 from rfl)
    rw [sub87] at ex87
    let m88 := advanceRegister c.base 87 m87 .x14 ((word len - 1#64))
    obtain ⟨h87,l88⟩ := l87.writeReg (j:=88) e .x14 ((word len - 1#64)) rfl (by decide) rfl ex87
    have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl
    have p88_14 : m88.regs.get? .x14 = some ((word len - 1#64)) := by
      simp (disch := decide) only [m88,m87,m86,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run88 := (stepBranch (j:=83) (k:=89) e l88 8172
      (.Regidx 14) (.Regidx 0) .BNE ((word len - 1#64)) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p88_14)) rfl).1
    have test88 : BehaviourPenalty.RISCV64.branchTaken .BNE ((word len - 1#64)) (0#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test88] at run88
    let m83 := redirect c.base 88 83 m88
    obtain ⟨h88,l83⟩ := l88.taken (j:=83) e run88
    have r88 : Recorded c (event c.base 88) m88 m83 := h88.recorded rfl
    refine ⟨m83, (r86 (r87 (r88 (.done _)))), h.fixed.update l83.stable ?_ l83.loaded rfl, l83.pc, ?_⟩
    · simp (disch := decide) only [m83,m88,m87,m86,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack]
    have decrement := word_pred len _safe
    simp (disch := decide) only [regs65,m83,m88,m87,m86,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true,decrement]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p86_11 : m86.regs.get? .x11 = some ((c.a.input + word pos)) := by
      simp (disch := decide) only [m86,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack]
    have ex86 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 86 m86) _ (.Regidx 11) (.Regidx 11) .ADDI ((c.a.input + word pos)) 1
      (reg11 _ _ ((prepare_read (by decide)).trans p86_11)) (put11 _ _)
    let m87 := advanceRegister c.base 86 m86 .x11 (((c.a.input + word pos) + 1#64))
    obtain ⟨h86,l87⟩ := l86.writeReg (j:=87) e .x11 (((c.a.input + word pos) + 1#64)) rfl (by decide) rfl ex86
    have r86 : Recorded c (event c.base 86) m86 m87 := h86.recorded rfl
    have p87_14 : m87.regs.get? .x14 = some (word len) := by
      simp (disch := decide) only [m87,advance_known,advance_other,store_other,redirected,proceeded,m86,rchar,rlen,rv,rroom,rcursor,h.fixed.stack]
    have ex87 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 87 m87) _ (.Regidx 14) (.Regidx 14) .ADDI (word len) 4095
      (reg14 _ _ ((prepare_read (by decide)).trans p87_14)) (put14 _ _)
    have sub87 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4095#12) = -1#64 from rfl)
    rw [sub87] at ex87
    let m88 := advanceRegister c.base 87 m87 .x14 ((word len - 1#64))
    obtain ⟨h87,l88⟩ := l87.writeReg (j:=88) e .x14 ((word len - 1#64)) rfl (by decide) rfl ex87
    have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl
    have p88_14 : m88.regs.get? .x14 = some ((word len - 1#64)) := by
      simp (disch := decide) only [m88,m87,m86,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run88 := (stepBranch (j:=83) (k:=89) e l88 8172
      (.Regidx 14) (.Regidx 0) .BNE ((word len - 1#64)) (0#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p88_14)) rfl).1
    have test88 : BehaviourPenalty.RISCV64.branchTaken .BNE ((word len - 1#64)) (0#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test88] at run88
    let m89 := proceed c.base 88 m88
    obtain ⟨h88,l89⟩ := l88.fall (j:=89) e rfl run88
    have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
    refine ⟨m89, (r86 (r87 (r88 (.done _)))), h.fixed.update l89.stable ?_ l89.loaded rfl, l89.pc, ?_⟩
    · simp (disch := decide) only [m89,m88,m87,m86,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack]
    have decrement := word_pred len _safe
    simp (disch := decide) only [regs70,m89,m88,m87,m86,advance_known,advance_other,store_other,redirected,proceeded,rchar,rlen,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true,decrement]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem advanceBlock70 (e : Boundary c p s) (off n : Nat) : Advances c p s (.g70 off n) := by
  intro x t _seen _safe h
  have pc : t.regs.get? .PC = some (sitePC c.base 89) := h.pc
  have _regs : t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off)) := h.values
  rcases _regs with ⟨rv,rroom,rcursor⟩
  let m89 := t
  have l89 : Live c p s m89 89 := ⟨h.fixed.stable, h.fixed.loaded, pc⟩
  change ∃ u, Segment c.base c.caller t [event c.base 89 none, event c.base 90 none, event c.base 91 none, event c.base 92 none] u ∧ AtGate c p s x u (if (word n - 1#64) ≠ 0#64 then .g59 (off+136) (n-1) else .g74)
  split
  · rename_i hb
    have p89_17 : m89.regs.get? .x17 = some ((c.a.input + word off)) := by
      simp (disch := decide) only [m89,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack]
    have ex89 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 89 m89) _ (.Regidx 17) (.Regidx 17) .ADDI ((c.a.input + word off)) 136
      (reg17 _ _ ((prepare_read (by decide)).trans p89_17)) (put17 _ _)
    let m90 := advanceRegister c.base 89 m89 .x17 (((c.a.input + word off) + 136#64))
    obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x17 (((c.a.input + word off) + 136#64)) rfl (by decide) rfl ex89
    have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
    have p90_16 : m90.regs.get? .x16 = some ((c.a.q.event 0 - word off)) := by
      simp (disch := decide) only [m90,advance_known,advance_other,store_other,redirected,proceeded,m89,rv,rroom,rcursor,h.fixed.stack]
    have ex90 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 90 m90) _ (.Regidx 16) (.Regidx 16) .ADDI ((c.a.q.event 0 - word off)) 3960
      (reg16 _ _ ((prepare_read (by decide)).trans p90_16)) (put16 _ _)
    have sub90 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 3960 = a - 136#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (3960#12) = -136#64 from rfl)
    rw [sub90] at ex90
    let m91 := advanceRegister c.base 90 m90 .x16 (((c.a.q.event 0 - word off) - 136#64))
    obtain ⟨h90,l91⟩ := l90.writeReg (j:=91) e .x16 (((c.a.q.event 0 - word off) - 136#64)) rfl (by decide) rfl ex90
    have r90 : Recorded c (event c.base 90) m90 m91 := h90.recorded rfl
    have p91_15 : m91.regs.get? .x15 = some (word n) := by
      simp (disch := decide) only [m91,advance_known,advance_other,store_other,redirected,proceeded,m90,m89,rv,rroom,rcursor,h.fixed.stack]
    have ex91 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 91 m91) _ (.Regidx 15) (.Regidx 15) .ADDI (word n) 4095
      (reg15 _ _ ((prepare_read (by decide)).trans p91_15)) (put15 _ _)
    have sub91 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4095#12) = -1#64 from rfl)
    rw [sub91] at ex91
    let m92 := advanceRegister c.base 91 m91 .x15 ((word n - 1#64))
    obtain ⟨h91,l92⟩ := l91.writeReg (j:=92) e .x15 ((word n - 1#64)) rfl (by decide) rfl ex91
    have r91 : Recorded c (event c.base 91) m91 m92 := h91.recorded rfl
    have p92_15 : m92.regs.get? .x15 = some ((word n - 1#64)) := by
      simp (disch := decide) only [m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run92 := (stepBranch (j:=75) (k:=93) e l92 8124
      (.Regidx 15) (.Regidx 0) .BNE ((word n - 1#64)) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p92_15)) rfl).1
    have test92 : BehaviourPenalty.RISCV64.branchTaken .BNE ((word n - 1#64)) (0#64) = true := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test92] at run92
    let m75 := redirect c.base 92 75 m92
    obtain ⟨h92,l75⟩ := l92.taken (j:=75) e run92
    have r92 : Recorded c (event c.base 92) m92 m75 := h92.recorded rfl
    refine ⟨m75, (r89 (r90 (r91 (r92 (.done _))))), h.fixed.update l75.stable ?_ l75.loaded rfl, l75.pc, ?_⟩
    · simp (disch := decide) only [m75,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack]
    have decrement := word_pred n _safe
    simp (disch := decide) only [regs59,m75,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true,decrement]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i hb
    have p89_17 : m89.regs.get? .x17 = some ((c.a.input + word off)) := by
      simp (disch := decide) only [m89,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack]
    have ex89 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 89 m89) _ (.Regidx 17) (.Regidx 17) .ADDI ((c.a.input + word off)) 136
      (reg17 _ _ ((prepare_read (by decide)).trans p89_17)) (put17 _ _)
    let m90 := advanceRegister c.base 89 m89 .x17 (((c.a.input + word off) + 136#64))
    obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x17 (((c.a.input + word off) + 136#64)) rfl (by decide) rfl ex89
    have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
    have p90_16 : m90.regs.get? .x16 = some ((c.a.q.event 0 - word off)) := by
      simp (disch := decide) only [m90,advance_known,advance_other,store_other,redirected,proceeded,m89,rv,rroom,rcursor,h.fixed.stack]
    have ex90 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 90 m90) _ (.Regidx 16) (.Regidx 16) .ADDI ((c.a.q.event 0 - word off)) 3960
      (reg16 _ _ ((prepare_read (by decide)).trans p90_16)) (put16 _ _)
    have sub90 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 3960 = a - 136#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (3960#12) = -136#64 from rfl)
    rw [sub90] at ex90
    let m91 := advanceRegister c.base 90 m90 .x16 (((c.a.q.event 0 - word off) - 136#64))
    obtain ⟨h90,l91⟩ := l90.writeReg (j:=91) e .x16 (((c.a.q.event 0 - word off) - 136#64)) rfl (by decide) rfl ex90
    have r90 : Recorded c (event c.base 90) m90 m91 := h90.recorded rfl
    have p91_15 : m91.regs.get? .x15 = some (word n) := by
      simp (disch := decide) only [m91,advance_known,advance_other,store_other,redirected,proceeded,m90,m89,rv,rroom,rcursor,h.fixed.stack]
    have ex91 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 91 m91) _ (.Regidx 15) (.Regidx 15) .ADDI (word n) 4095
      (reg15 _ _ ((prepare_read (by decide)).trans p91_15)) (put15 _ _)
    have sub91 (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1#64 := by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (a + ·) (show sign_extend (m := 64) (4095#12) = -1#64 from rfl)
    rw [sub91] at ex91
    let m92 := advanceRegister c.base 91 m91 .x15 ((word n - 1#64))
    obtain ⟨h91,l92⟩ := l91.writeReg (j:=92) e .x15 ((word n - 1#64)) rfl (by decide) rfl ex91
    have r91 : Recorded c (event c.base 91) m91 m92 := h91.recorded rfl
    have p92_15 : m92.regs.get? .x15 = some ((word n - 1#64)) := by
      simp (disch := decide) only [m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,show (7:Word) = 7#64 from rfl]
    have run92 := (stepBranch (j:=75) (k:=93) e l92 8124
      (.Regidx 15) (.Regidx 0) .BNE ((word n - 1#64)) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p92_15)) rfl).1
    have test92 : BehaviourPenalty.RISCV64.branchTaken .BNE ((word n - 1#64)) (0#64) = false := by
      simpa [BehaviourPenalty.RISCV64.branchTaken, zopz0zI_u, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def, ge_iff_le,ne_eq] using hb
    rw [test92] at run92
    let m93 := proceed c.base 92 m92
    obtain ⟨h92,l93⟩ := l92.fall (j:=93) e rfl run92
    have r92 : Recorded c (event c.base 92) m92 m93 := h92.recorded rfl
    refine ⟨m93, (r89 (r90 (r91 (r92 (.done _))))), h.fixed.update l93.stable ?_ l93.loaded rfl, l93.pc, ?_⟩
    · simp (disch := decide) only [m93,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack]
    have decrement := word_pred n _safe
    simp (disch := decide) only [regs74,m93,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,rv,rroom,rcursor,h.fixed.stack,and_self,eq_self_iff_true,decrement]
    all_goals simp [Input.field,word,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.CheckEvent.RISCV64
