import Models.CtlPruneRISCV64Cases
import Proofs.CtlPruneRISCV64Advance
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {pos : Nat} {f : Fields}

theorem longDelayPath (e : Boundary c p s) (h : Advanced c p s t pos f)
    (cond1 : ¬ ((answer c pos).key >>> 3 = 1#64))
    (cond3 : (answer c pos).key >>> 3 = 3#64)
    (cond4 : (answer c pos).key &&& 7#64 = 0#64)
    (cond5 : ¬ ((answer c pos).value < 86400#64)) :
    ∃ u, Segment c.base c.caller t (longDelayEvents c) u ∧
      Cursor c p s u (pos+(answer c pos).next.toNat) {f with delay := duration (answer c pos).value} := by
  have item1 : c.localWord (c.frame+72) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  let a1 := (view p t).write64 (c.frame+72) (duration (answer c pos).value)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a (view p t) a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  let m36 := t
  have l36 : Live c p s m36 36 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex36 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 36 m36) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1
    rfl (put5 _ _)
  let m37 := advanceRegister c.base 36 m36 .x5 (1#64)
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x5 (1#64) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have p37_15 : m37.regs.get? .x15 = some ((answer c pos).key >>> 3) := by
    simp (disch := decide) only [m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have p37_5 : m37.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have run37 := (stepBranch (j:=45) (k:=38) e l37 32
    (.Regidx 15) (.Regidx 5) .BNE ((answer c pos).key >>> 3) (1#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p37_15)) (reg5 _ _ ((prepare_read (by decide)).trans p37_5))).1
  have test37 : BehaviourPenalty.RISCV64.branchTaken .BNE ((answer c pos).key >>> 3) (1#64) = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,cond1]
  rw [test37] at run37
  let m45 := redirect c.base 37 45 m37
  obtain ⟨h37,l45⟩ := l37.taken (j:=45) e run37
  have r37 : Recorded c (event c.base 37) m37 m45 := h37.recorded rfl
  have ex45 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 45 m45) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 3
    rfl (put5 _ _)
  let m46 := advanceRegister c.base 45 m45 .x5 (3#64)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x5 (3#64) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have p46_15 : m46.regs.get? .x15 = some ((answer c pos).key >>> 3) := by
    simp (disch := decide) only [m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have p46_5 : m46.regs.get? .x5 = some (3#64) := by
    simp (disch := decide) only [m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have run46 := (stepBranch (j:=15) (k:=47) e l46 8068
    (.Regidx 15) (.Regidx 5) .BNE ((answer c pos).key >>> 3) (3#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p46_15)) (reg5 _ _ ((prepare_read (by decide)).trans p46_5))).1
  have test46 : BehaviourPenalty.RISCV64.branchTaken .BNE ((answer c pos).key >>> 3) (3#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,cond3]
  rw [test46] at run46
  let m47 := proceed c.base 46 m46
  obtain ⟨h46,l47⟩ := l46.fall (j:=47) e rfl run46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have p47_16 : m47.regs.get? .x16 = some ((answer c pos).key &&& 7#64) := by
    simp (disch := decide) only [m47,m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have run47 := (stepBranch (j:=15) (k:=48) e l47 8064
    (.Regidx 16) (.Regidx 0) .BNE ((answer c pos).key &&& 7#64) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p47_16)) rfl).1
  have test47 : BehaviourPenalty.RISCV64.branchTaken .BNE ((answer c pos).key &&& 7#64) (0#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,cond4]
  rw [test47] at run47
  let m48 := proceed c.base 47 m47
  obtain ⟨h47,l48⟩ := l47.fall (j:=48) e rfl run47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have ex48 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 48 m48) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1350
    rfl (put5 _ _)
  let m49 := advanceRegister c.base 48 m48 .x5 (1350#64)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x5 (1350#64) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have p49_5 : m49.regs.get? .x5 = some (1350#64) := by
    simp (disch := decide) only [m49,advance_known,advance_other,store_other,redirected,proceeded,m48,m47,m46,m45,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have ex49 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 49 m49) _ (.Regidx 5) (.Regidx 5) .SLLI (1350#64) 6
    (reg5 _ _ ((prepare_read (by decide)).trans p49_5)) (put5 _ _)
  let m50 := advanceRegister c.base 49 m49 .x5 (86400#64)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x5 (86400#64) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have p50_17 : m50.regs.get? .x17 = some ((answer c pos).value) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have p50_5 : m50.regs.get? .x5 = some (86400#64) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have run50 := (stepBranch (j:=52) (k:=51) e l50 8
    (.Regidx 17) (.Regidx 5) .BLTU ((answer c pos).value) (86400#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p50_17)) (reg5 _ _ ((prepare_read (by decide)).trans p50_5))).1
  have test50 : BehaviourPenalty.RISCV64.branchTaken .BLTU ((answer c pos).value) (86400#64) = false := by
    change decide (Int.ofNat (answer c pos).value.toNat < Int.ofNat (86400#64).toNat) = _; rw [BitVec.lt_def] at cond5; exact decide_eq_false (fun h => cond5 (Int.ofNat_lt.mp h))
  rw [test50] at run50
  let m51 := proceed c.base 50 m50
  obtain ⟨h50,l51⟩ := l50.fall (j:=51) e rfl run50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have p51_5 : m51.regs.get? .x5 = some (86400#64) := by
    simp (disch := decide) only [m51,advance_known,advance_other,store_other,redirected,proceeded,m50,m49,m48,m47,m46,m45,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have ex51 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 51 m51) _ (.Regidx 5) (.Regidx 17) .ADDI (86400#64) 0
    (reg5 _ _ ((prepare_read (by decide)).trans p51_5)) (put17 _ _)
  have same51 : BehaviourPenalty.RISCV64.immediateResult .ADDI (86400#64) 0 = 86400#64 := by
    change 86400#64 + 0#64 = _
    simp
  rw [same51] at ex51
  let m52 := advanceRegister c.base 51 m51 .x17 (86400#64)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x17 (86400#64) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have ex52 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 52 m52) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 1000
    rfl (put5 _ _)
  let m53 := advanceRegister c.base 52 m52 .x5 (1000#64)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x5 (1000#64) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have p53_17 : m53.regs.get? .x17 = some (86400#64) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have p53_5 : m53.regs.get? .x5 = some (1000#64) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have ex53 := ShellSize.RISCV64.execute_multiply (prepared c.base 53 m53) (.Regidx 17) (.Regidx 5) (.Regidx 17) _ _ _
    (reg17 _ _ ((prepare_read (by decide)).trans p53_17)) (reg5 _ _ ((prepare_read (by decide)).trans p53_5)) (put17 _ _)
  let m54 := advanceRegister c.base 53 m53 .x17 (86400#64 * 1000)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x17 (86400#64 * 1000) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have p54_2 : m54.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m54,advance_known,advance_other,store_other,redirected,proceeded,m53,m52,m51,m50,m49,m48,m47,m46,m45,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have p54_17 : m54.regs.get? .x17 = some (86400#64 * 1000) := by
    simp (disch := decide) only [m54,advance_known,advance_other,store_other,redirected,proceeded,m53,m52,m51,m50,m49,m48,m47,m46,m45,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have ok54 : c.writable (c.frame+72) := (.inl item1)
  let m55 := storeAdvanced p c.base 54 m54 (c.frame+72) (86400#64 * 1000)
  obtain ⟨h54,l55⟩ := l54.store (j:=55) (ptr:=c.frame) (a:=c.frame+72) (word:=86400#64 * 1000) e
    (.Regidx 17) (.Regidx 2) 72 rfl ok54 (e.writeAligned _ ok54) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p54_2)) (reg17 _ _ ((prepare_read (by decide)).trans p54_17)) rfl
  have r54 : Recorded c (event c.base 54 (some (c.frame+72,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p54_2]; rfl
  let m15 := redirect c.base 55 15 m55
  obtain ⟨h55,l15⟩ := stepJump (j:=15) e l55 2096992 rfl rfl
  have r55 : Recorded c (event c.base 55) m55 m15 := h55.recorded rfl
  have frame1 : Same c p s m55 := store_frame (t:=m54) (b:=c.base) (i:=54)
    (v:=86400#64 * 1000) e h.frame ok54
  have eq : view p m15 = a1 := by
    change view p m55 = _
    rw [show view p m55 = (view p m54).write64 (c.frame+72) (86400#64 * 1000) from store_view e _ _ _ _ _]
    unfold a1 duration
    have cut : ¬(answer c pos).value < 86400 := cond5
    rw [if_neg cut]
    rfl
  refine ⟨m15,?_,⟨⟨⟨l15.stable,frame1,by rw [eq]; exact h.saved.delayWords e pos⟩,l15.pc,?_⟩,by rw [eq]; exact still1⟩⟩
  · exact (r36 (r37 (r45 (r46 (r47 (r48 (r49 (r50 (r51 (r52 (r53 (r54 (r55 (.done _))))))))))))))
  · simp (disch := decide) only [m15,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack]

end Libp2p.CtlPrune.RISCV64
