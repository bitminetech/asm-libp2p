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

theorem takeLaunch (e : Boundary c p s) (h : Looking c p s t pos (c.base+224))
    (valid : usable c.a.q) :
    ∃ u, Segment c.base c.caller t (limitEvents c ++ startEvents c) u ∧ Tracking c p s u pos 0 (c.base+256) := by
  have len  : ¬257 ≤ (fields c.a.q).size.toNat := by unfold usable at valid; omega
  have num  : (fields c.a.q).size.toNat < 257 := by omega
  have wide  : (fields c.a.q).size < 257#64 := by rw [BitVec.lt_def]; exact num
  let m56 := t
  have l56 : Live c p s m56 56 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p56_2 : m56.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m56,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok56 : c.access (c.frame+64) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))⟩)
  have value56 : loadWord p m56 (c.frame+64) = (fields c.a.q).size := by
    rw [readView]; exact h.saved.size
  let m57 := advanceRegister c.base 56 m56 .x14 ((fields c.a.q).size)
  obtain ⟨h56,l57⟩ := l56.load (j:=57) (ptr:=c.frame) (a:=c.frame+64) (word:=(fields c.a.q).size) e
    (.Regidx 2) (.Regidx 14) 64 .x14 id rfl ok56 (e.readAligned _ _ ok56) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p56_2)) value56 put14 rfl (by decide) rfl
  have r56 : Recorded c (event c.base 56 (some (c.frame+64,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p56_2]; rfl
  have ex57 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 57 m57) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 257
    rfl (put5 _ _)
  let m58 := advanceRegister c.base 57 m57 .x5 (257#64)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x5 (257#64) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have p58_14 : m58.regs.get? .x14 = some ((fields c.a.q).size) := by
    simp (disch := decide) only [m58,m57,m56,advance_known,advance_other,store_other,redirected,proceeded,h.stack,show (7:Word) = 7#64 from rfl]
  have p58_5 : m58.regs.get? .x5 = some (257#64) := by
    simp (disch := decide) only [m58,m57,m56,advance_known,advance_other,store_other,redirected,proceeded,h.stack,show (7:Word) = 7#64 from rfl]
  have run58 := (stepBranch (j:=99) (k:=59) e l58 164
    (.Regidx 14) (.Regidx 5) .BGEU ((fields c.a.q).size) (257#64) rfl rfl rfl (reg14 _ _ ((prepare_read (by decide)).trans p58_14)) (reg5 _ _ ((prepare_read (by decide)).trans p58_5))).1
  have test58 : BehaviourPenalty.RISCV64.branchTaken .BGEU ((fields c.a.q).size) (257#64) = false := by
    change decide (Int.ofNat (257#64).toNat ≤ Int.ofNat (fields c.a.q).size.toNat) = _; exact decide_eq_false (fun q => len (Int.ofNat_le.mp q))
  rw [test58] at run58
  let m59 := proceed c.base 58 m58
  obtain ⟨h58,l59⟩ := l58.fall (j:=59) e rfl run58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have p59_2 : m59.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m59,advance_known,advance_other,store_other,redirected,proceeded,m58,m57,m56,h.stack]
  have ok59 : c.access (c.frame+56) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩)
  have value59 : loadWord p m59 (c.frame+56) = c.a.cursor (fields c.a.q).start := by
    rw [readView]; exact h.saved.start valid
  let m60 := advanceRegister c.base 59 m59 .x15 (c.a.cursor (fields c.a.q).start)
  obtain ⟨h59,l60⟩ := l59.load (j:=60) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.cursor (fields c.a.q).start) e
    (.Regidx 2) (.Regidx 15) 56 .x15 id rfl ok59 (e.readAligned _ _ ok59) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p59_2)) value59 put15 rfl (by decide) rfl
  have r59 : Recorded c (event c.base 59 (some (c.frame+56,8))) m59 m60 := by
    apply h59.recorded
    change event c.base 59 ((m59.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p59_2]; rfl
  have p60_2 : m60.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m60,advance_known,advance_other,store_other,redirected,proceeded,m59,m58,m57,m56,h.stack]
  have ok60 : c.access (c.frame+16) 8 := (.inl ⟨rfl,(.inl (.inr (.inl rfl)))⟩)
  have value60 : loadWord p m60 (c.frame+16) = c.a.request := by
    rw [readView]; exact h.saved.request
  let m61 := advanceRegister c.base 60 m60 .x16 (c.a.request)
  obtain ⟨h60,l61⟩ := l60.load (j:=61) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.request) e
    (.Regidx 2) (.Regidx 16) 16 .x16 id rfl ok60 (e.readAligned _ _ ok60) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p60_2)) value60 put16 rfl (by decide) rfl
  have r60 : Recorded c (event c.base 60 (some (c.frame+16,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p60_2]; rfl
  have p61_16 : m61.regs.get? .x16 = some (c.a.request) := by
    simp (disch := decide) only [m61,advance_known,advance_other,store_other,redirected,proceeded,m60,m59,m58,m57,m56,h.stack]
  have ok61 : c.access (c.a.request+16) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inl rfl))))⟩)
  have value61 : loadWord p m61 (c.a.request+16) = word c.a.q.count := by
    rw [readView]; exact h.fresh.header.2.2.1
  let m62 := advanceRegister c.base 61 m61 .x16 (word c.a.q.count)
  obtain ⟨h61,l62⟩ := l61.load (j:=62) (ptr:=c.a.request) (a:=c.a.request+16) (word:=word c.a.q.count) e
    (.Regidx 16) (.Regidx 16) 16 .x16 id rfl ok61 (e.readAligned _ _ ok61) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p61_16)) value61 put16 rfl (by decide) rfl
  have r61 : Recorded c (event c.base 61 (some (c.a.request+16,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x16).map fun a => (a+16#64,8)) = _
    rw [p61_16]; rfl
  have p62_2 : m62.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m62,advance_known,advance_other,store_other,redirected,proceeded,m61,m60,m59,m58,m57,m56,h.stack]
  have ok62 : c.access (c.frame+24) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inl rfl))))⟩)
  have value62 : loadWord p m62 (c.frame+24) = c.a.topics := by
    rw [readView]; exact h.saved.topics
  let m63 := advanceRegister c.base 62 m62 .x11 (c.a.topics)
  obtain ⟨h62,l63⟩ := l62.load (j:=63) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.topics) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok62 (e.readAligned _ _ ok62) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p62_2)) value62 put11 rfl (by decide) rfl
  have r62 : Recorded c (event c.base 62 (some (c.frame+24,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p62_2]; rfl
  have p63_2 : m63.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m63,advance_known,advance_other,store_other,redirected,proceeded,m62,m61,m60,m59,m58,m57,m56,h.stack]
  have ok63 : c.access (c.frame+32) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))))⟩)
  have value63 : loadWord p m63 (c.frame+32) = c.a.cells := by
    rw [readView]; exact h.saved.cells
  let m64 := advanceRegister c.base 63 m63 .x10 (c.a.cells)
  obtain ⟨h63,l64⟩ := l63.load (j:=64) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.cells) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok63 (e.readAligned _ _ ok63) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p63_2)) value63 put10 rfl (by decide) rfl
  have r63 : Recorded c (event c.base 63 (some (c.frame+32,8))) m63 m64 := by
    apply h63.recorded
    change event c.base 63 ((m63.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p63_2]; rfl
  refine ⟨m64,?_,⟨⟨⟨⟨l64.stable,h.frame,h.saved⟩,l64.pc,?_⟩,h.fresh⟩,?_,?_,?_,?_,?_⟩⟩
  · exact (r56 (r57 (r58 (r59 (r60 (r61 (r62 (r63 (.done _)))))))))
  all_goals simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,m57,m56,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id,cellNext,topicNext,indexStep]
  all_goals simp [Args.cell,Args.topic,word]

end Libp2p.CtlPrune.RISCV64
