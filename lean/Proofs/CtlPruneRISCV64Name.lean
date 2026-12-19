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

theorem namePath (e : Boundary c p s) (h : Advanced c p s t pos f)
    (cond1 : (answer c pos).key >>> 3 = 1#64)
    (cond2 : (answer c pos).key &&& 7#64 = 2#64) :
    ∃ u, Segment c.base c.caller t (nameEvents c) u ∧
      Cursor c p s u (pos+(answer c pos).next.toNat) ⟨pos+(answer c pos).value.toNat,(answer c pos).length,f.delay⟩ := by
  have item1 : c.localWord (c.frame+56) := (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  let a1 := (view p t).write64 (c.frame+56) (c.a.cursor pos + (answer c pos).value)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a (view p t) a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  have reply1 : Reply c pos a1 := Reply.temp e h.reply item1 (low56 c) _
  have item2 : c.localWord (c.frame+64) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  let a2 := a1.write64 (c.frame+64) ((answer c pos).length)
  have still2 : Inputs c.a a2.read64 a2.read8 :=
    (show Untouched c.a a1 a2 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)).inputs e.geometry still1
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
  have test37 : BehaviourPenalty.RISCV64.branchTaken .BNE ((answer c pos).key >>> 3) (1#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,cond1]
  rw [test37] at run37
  let m38 := proceed c.base 37 m37
  obtain ⟨h37,l38⟩ := l37.fall (j:=38) e rfl run37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have ex38 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 38 m38) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 2
    rfl (put5 _ _)
  let m39 := advanceRegister c.base 38 m38 .x5 (2#64)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x5 (2#64) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have p39_16 : m39.regs.get? .x16 = some ((answer c pos).key &&& 7#64) := by
    simp (disch := decide) only [m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have p39_5 : m39.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack,show (7:Word) = 7#64 from rfl]
  have run39 := (stepBranch (j:=15) (k:=40) e l39 8096
    (.Regidx 16) (.Regidx 5) .BNE ((answer c pos).key &&& 7#64) (2#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p39_16)) (reg5 _ _ ((prepare_read (by decide)).trans p39_5))).1
  have test39 : BehaviourPenalty.RISCV64.branchTaken .BNE ((answer c pos).key &&& 7#64) (2#64) = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,cond2]
  rw [test39] at run39
  let m40 := proceed c.base 39 m39
  obtain ⟨h39,l40⟩ := l39.fall (j:=40) e rfl run39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have p40_14 : m40.regs.get? .x14 = some (c.a.cursor pos) := by
    simp (disch := decide) only [m40,advance_known,advance_other,store_other,redirected,proceeded,m39,m38,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have p40_17 : m40.regs.get? .x17 = some ((answer c pos).value) := by
    simp (disch := decide) only [m40,advance_known,advance_other,store_other,redirected,proceeded,m39,m38,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have ex40 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 40 m40) _ (.Regidx 14) (.Regidx 17) (.Regidx 17) .ADD (c.a.cursor pos) ((answer c pos).value)
    (reg14 _ _ ((prepare_read (by decide)).trans p40_14)) (reg17 _ _ ((prepare_read (by decide)).trans p40_17)) (put17 _ _)
  let m41 := advanceRegister c.base 40 m40 .x17 (c.a.cursor pos + (answer c pos).value)
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x17 (c.a.cursor pos + (answer c pos).value) rfl (by decide) rfl ex40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  have p41_2 : m41.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m41,advance_known,advance_other,store_other,redirected,proceeded,m40,m39,m38,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have p41_17 : m41.regs.get? .x17 = some (c.a.cursor pos + (answer c pos).value) := by
    simp (disch := decide) only [m41,advance_known,advance_other,store_other,redirected,proceeded,m40,m39,m38,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have ok41 : c.writable (c.frame+56) := (.inl item1)
  let m42 := storeAdvanced p c.base 41 m41 (c.frame+56) (c.a.cursor pos + (answer c pos).value)
  obtain ⟨h41,l42⟩ := l41.store (j:=42) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.cursor pos + (answer c pos).value) e
    (.Regidx 17) (.Regidx 2) 56 rfl ok41 (e.writeAligned _ ok41) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p41_2)) (reg17 _ _ ((prepare_read (by decide)).trans p41_17)) rfl
  have r41 : Recorded c (event c.base 41 (some (c.frame+56,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p41_2]; rfl
  have p42_2 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,advance_known,advance_other,store_other,redirected,proceeded,m41,m40,m39,m38,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have ok42 : c.access (c.frame+112) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))))⟩)
  have value42 : loadWord p m42 (c.frame+112) = (answer c pos).length := by
    rw [readView,show view p m42 = a1 by simp only [m42,m41,m40,m39,m38,m37,m36,store_view e,kept_view]; rfl]; exact reply1.size
  let m43 := advanceRegister c.base 42 m42 .x17 ((answer c pos).length)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.frame) (a:=c.frame+112) (word:=(answer c pos).length) e
    (.Regidx 2) (.Regidx 17) 112 .x17 id rfl ok42 (e.readAligned _ _ ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p42_2)) value42 put17 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+112,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p42_2]; rfl
  have p43_2 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,advance_known,advance_other,store_other,redirected,proceeded,m42,m41,m40,m39,m38,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have p43_17 : m43.regs.get? .x17 = some ((answer c pos).length) := by
    simp (disch := decide) only [m43,advance_known,advance_other,store_other,redirected,proceeded,m42,m41,m40,m39,m38,m37,m36,h.old,h.field,h.wire,h.value,h.stack]
  have ok43 : c.writable (c.frame+64) := (.inl item2)
  let m44 := storeAdvanced p c.base 43 m43 (c.frame+64) ((answer c pos).length)
  obtain ⟨h43,l44⟩ := l43.store (j:=44) (ptr:=c.frame) (a:=c.frame+64) (word:=(answer c pos).length) e
    (.Regidx 17) (.Regidx 2) 64 rfl ok43 (e.writeAligned _ ok43) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p43_2)) (reg17 _ _ ((prepare_read (by decide)).trans p43_17)) rfl
  have r43 : Recorded c (event c.base 43 (some (c.frame+64,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p43_2]; rfl
  let m15 := redirect c.base 44 15 m44
  obtain ⟨h44,l15⟩ := stepJump (j:=15) e l44 2097036 rfl rfl
  have r44 : Recorded c (event c.base 44) m44 m15 := h44.recorded rfl
  have frame1 : Same c p s m42 := store_frame (t:=m41) (b:=c.base) (i:=41)
    (v:=c.a.cursor pos + (answer c pos).value) e h.frame ok41
  have frame2 : Same c p s m44 := store_frame (t:=m43) (b:=c.base) (i:=43)
    (v:=(answer c pos).length) e frame1 ok43
  have eq : view p m15 = a2 := by
    change view p m44 = _
    simp only [m44,m43,m42,m41,store_view e,kept_view]
    rfl
  refine ⟨m15,?_,⟨⟨⟨l15.stable,frame2,by rw [eq]; exact h.saved.topicWords e pos⟩,l15.pc,?_⟩,by rw [eq]; exact still2⟩⟩
  · exact (r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (.done _))))))))))
  · simp (disch := decide) only [m15,m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.old,h.field,h.wire,h.value,h.stack]

end Libp2p.CtlPrune.RISCV64
