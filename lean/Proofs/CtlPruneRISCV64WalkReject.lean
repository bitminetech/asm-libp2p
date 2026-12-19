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

theorem takeReject (e : Boundary c p s) (h : Looking c p s t pos (c.base+224))
    (valid : ¬usable c.a.q) :
    ∃ u, Segment c.base c.caller t (limitEvents c) u ∧ Looking c p s u pos (c.base+396) := by
  have len  : 257 ≤ (fields c.a.q).size.toNat := by unfold usable at valid; omega
  have num  : ¬(fields c.a.q).size.toNat < 257 := by omega
  have wide  : ¬(fields c.a.q).size < 257#64 := by rw [BitVec.lt_def]; exact num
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
  have test58 : BehaviourPenalty.RISCV64.branchTaken .BGEU ((fields c.a.q).size) (257#64) = true := by
    change decide (Int.ofNat (257#64).toNat ≤ Int.ofNat (fields c.a.q).size.toNat) = _; exact decide_eq_true (Int.ofNat_le.mpr len)
  rw [test58] at run58
  let m99 := redirect c.base 58 99 m58
  obtain ⟨h58,l99⟩ := l58.taken (j:=99) e run58
  have r58 : Recorded c (event c.base 58) m58 m99 := h58.recorded rfl
  refine ⟨m99,?_,⟨⟨⟨l99.stable,h.frame,h.saved⟩,l99.pc,?_⟩,h.fresh⟩⟩
  · exact (r56 (r57 (r58 (.done _))))
  all_goals simp (disch := decide) only [m99,m58,m57,m56,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id,cellNext,topicNext,indexStep]

end Libp2p.CtlPrune.RISCV64
