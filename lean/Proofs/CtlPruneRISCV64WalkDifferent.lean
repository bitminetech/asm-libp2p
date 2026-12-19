import Proofs.CtlPruneRISCV64Tracking
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {pos i j : Nat}

theorem takeDifferent (e : Boundary c p s) (h : Tracking c p s t pos i (c.base+256))
    (hi : i < c.a.q.count)
    (used : (c.a.q.row i).mesh.departure.used ≠ 0#64)
    (sz : (c.a.q.row i).name.length ≠ (fields c.a.q).size.toNat) :
    ∃ u, Segment c.base c.caller t (doneEvents c ++ usedEvents c i ++ sizeEvents c i) u ∧ Tracking c p s u pos i (c.base+316) := by
  have more := countDown e.geometry hi
  have sameSize := sizeNe (by have := e.geometry.names i hi; omega) sz
  let m64 := t
  have l64 : Live c p s m64 64 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p64_16 : m64.regs.get? .x16 = some (word (c.a.q.count - i)) := by
    simp (disch := decide) only [m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,show (7:Word) = 7#64 from rfl]
  have run64 := (stepBranch (j:=99) (k:=65) e l64 140
    (.Regidx 16) (.Regidx 0) .BEQ (word (c.a.q.count - i)) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p64_16)) rfl).1
  have test64 : BehaviourPenalty.RISCV64.branchTaken .BEQ (word (c.a.q.count - i)) (0#64) = false := by
    exact beq_eq_false_iff_ne.mpr more
  rw [test64] at run64
  let m65 := proceed c.base 64 m64
  obtain ⟨h64,l65⟩ := l64.fall (j:=65) e rfl run64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have p65_11 : m65.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m65,advance_known,advance_other,store_other,redirected,proceeded,m64,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ok65 : c.access (c.a.topic i) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr ⟨i,hi,(.inl rfl)⟩))))))⟩)
  have value65 : loadWord p m65 (c.a.topic i) = (c.a.q.row i).mesh.departure.used := by
    rw [readView]; exact (h.fresh.records i hi).fields.used
  let m66 := advanceRegister c.base 65 m65 .x17 ((c.a.q.row i).mesh.departure.used)
  obtain ⟨h65,l66⟩ := l65.load (j:=66) (ptr:=c.a.topic i) (a:=c.a.topic i) (word:=(c.a.q.row i).mesh.departure.used) e
    (.Regidx 11) (.Regidx 17) 0 .x17 id rfl ok65 (e.readAligned _ _ ok65) (by change c.a.topic i + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p65_11)) value65 put17 rfl (by decide) rfl
  have r65 : Recorded c (event c.base 65 (some (c.a.topic i,8))) m65 m66 := by
    apply h65.recorded
    change event c.base 65 ((m65.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p65_11]; simp
  have p66_17 : m66.regs.get? .x17 = some ((c.a.q.row i).mesh.departure.used) := by
    simp (disch := decide) only [m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,show (7:Word) = 7#64 from rfl]
  have run66 := (stepBranch (j:=79) (k:=67) e l66 52
    (.Regidx 17) (.Regidx 0) .BEQ ((c.a.q.row i).mesh.departure.used) (0#64) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p66_17)) rfl).1
  have test66 : BehaviourPenalty.RISCV64.branchTaken .BEQ ((c.a.q.row i).mesh.departure.used) (0#64) = false := by
    exact beq_eq_false_iff_ne.mpr used
  rw [test66] at run66
  let m67 := proceed c.base 66 m66
  obtain ⟨h66,l67⟩ := l66.fall (j:=67) e rfl run66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  have p67_11 : m67.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m67,advance_known,advance_other,store_other,redirected,proceeded,m66,m65,m64,h.stack,h.cell,h.topic,h.size,h.src,h.count]
  have ok67 : c.access (c.a.topic i+16) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr ⟨i,hi,(.inr (.inl rfl))⟩))))))⟩)
  have value67 : loadWord p m67 (c.a.topic i+16) = word (c.a.q.row i).name.length := by
    rw [readView]; exact h.fresh.sizes i hi
  let m68 := advanceRegister c.base 67 m67 .x17 (word (c.a.q.row i).name.length)
  obtain ⟨h67,l68⟩ := l67.load (j:=68) (ptr:=c.a.topic i) (a:=c.a.topic i+16) (word:=word (c.a.q.row i).name.length) e
    (.Regidx 11) (.Regidx 17) 16 .x17 id rfl ok67 (e.readAligned _ _ ok67) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p67_11)) value67 put17 rfl (by decide) rfl
  have r67 : Recorded c (event c.base 67 (some (c.a.topic i+16,8))) m67 m68 := by
    apply h67.recorded
    change event c.base 67 ((m67.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p67_11]; rfl
  have p68_17 : m68.regs.get? .x17 = some (word (c.a.q.row i).name.length) := by
    simp (disch := decide) only [m68,m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,show (7:Word) = 7#64 from rfl]
  have p68_14 : m68.regs.get? .x14 = some ((fields c.a.q).size) := by
    simp (disch := decide) only [m68,m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,show (7:Word) = 7#64 from rfl]
  have run68 := (stepBranch (j:=79) (k:=69) e l68 44
    (.Regidx 17) (.Regidx 14) .BNE (word (c.a.q.row i).name.length) ((fields c.a.q).size) rfl rfl rfl (reg17 _ _ ((prepare_read (by decide)).trans p68_17)) (reg14 _ _ ((prepare_read (by decide)).trans p68_14))).1
  have test68 : BehaviourPenalty.RISCV64.branchTaken .BNE (word (c.a.q.row i).name.length) ((fields c.a.q).size) = true := by
    exact bne_iff_ne.mpr sameSize
  rw [test68] at run68
  let m79 := redirect c.base 68 79 m68
  obtain ⟨h68,l79⟩ := l68.taken (j:=79) e run68
  have r68 : Recorded c (event c.base 68) m68 m79 := h68.recorded rfl
  refine ⟨m79,?_,⟨⟨⟨⟨l79.stable,h.frame,h.saved⟩,l79.pc,?_⟩,h.fresh⟩,?_,?_,?_,?_,?_⟩⟩
  · exact (r64 (r65 (r66 (r67 (r68 (.done _))))))
  all_goals simp (disch := decide) only [m79,m68,m67,m66,m65,m64,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,h.size,h.src,h.count,id,cellNext,topicNext,indexStep]

end Libp2p.CtlPrune.RISCV64
