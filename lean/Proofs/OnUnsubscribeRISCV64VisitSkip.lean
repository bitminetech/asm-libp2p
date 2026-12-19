import Proofs.OnUnsubscribeRISCV64Position
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem visitSkip (e : Boundary c p s) (h : Visiting c p s t i j) (env : Environment c p s)
    (yes : active c.a.q i) (fit : j < c.a.q.peers) (test : ¬joined (c.a.q.row j)) :
    ∃ u, Segment c.base c.caller t (moreEvents c ++ memberEvents c i j) u ∧ Skipping c p s u i j := by
  have more := peerMore e.geometry fit
  have bits : (c.a.q.row j).leave.departure.member &&& 2#64 = 0#64 := by simpa [joined,ScoreMeshLeave.joined] using test
  have val := env.member i yes j fit (view p t) h.prior
  have prior : beforeRow c p s i (j+1) (project c.a (view p t)) := by
    rw [nextRow,if_neg test];exact h.prior
  let m56 := t
  have l56 : Live c p s m56 56 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p56_15 : m56.regs.get? .x15 = some (word (c.a.q.peers - j)) := by
    simp (disch := decide) only [m56,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining,show (7:Word) = 7#64 from rfl]
  have run56 := (stepBranch (j:=91) (k:=57) e l56 140
    (.Regidx 15) (.Regidx 0) .BEQ (word (c.a.q.peers - j)) (0#64) rfl rfl rfl (reg15 _ _ ((prepare_read (by decide)).trans p56_15)) rfl).1
  have test56 : BehaviourPenalty.RISCV64.branchTaken .BEQ (word (c.a.q.peers - j)) (0#64) = false := by
    exact beq_eq_false_iff_ne.mpr more
  rw [test56] at run56
  let m57 := proceed c.base 56 m56
  obtain ⟨h56,l57⟩ := l56.fall (j:=57) e rfl run56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have p57_10 : m57.regs.get? .x10 = some (c.a.cell i j) := by
    simp (disch := decide) only [m57,advance_known,advance_other,store_other,redirected,proceeded,m56,h.stack,h.cell,h.index,h.remaining]
  have ok57 : c.access (c.a.cell i j) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inl ⟨i,yes,j,fit,rfl⟩))))))⟩)
  have value57 : loadWord p m57 (c.a.cell i j) = (c.a.q.row j).leave.departure.member := by
    rw [readView];exact val
  let m58 := advanceRegister c.base 57 m57 .x16 ((c.a.q.row j).leave.departure.member)
  obtain ⟨h57,l58⟩ := l57.load (j:=58) (ptr:=c.a.cell i j) (a:=c.a.cell i j) (word:=(c.a.q.row j).leave.departure.member) e
    (.Regidx 10) (.Regidx 16) 0 .x16 id rfl ok57 (e.readAligned _ _ ok57) (by change c.a.cell i j + 0#64 = _; simp)
    (reg10 _ _ ((prepare_read (by decide)).trans p57_10)) value57 put16 rfl (by decide) rfl
  have r57 : Recorded c (event c.base 57 (some (c.a.cell i j,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p57_10]; simp
  have p58_16 : m58.regs.get? .x16 = some ((c.a.q.row j).leave.departure.member) := by
    simp (disch := decide) only [m58,advance_known,advance_other,store_other,redirected,proceeded,m57,m56,h.stack,h.cell,h.index,h.remaining]
  have ex58 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 58 m58) _ (.Regidx 16) (.Regidx 16) .ANDI ((c.a.q.row j).leave.departure.member) 2
    (reg16 _ _ ((prepare_read (by decide)).trans p58_16)) (put16 _ _)
  let m59 := advanceRegister c.base 58 m58 .x16 ((c.a.q.row j).leave.departure.member &&& 2#64)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x16 ((c.a.q.row j).leave.departure.member &&& 2#64) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have p59_16 : m59.regs.get? .x16 = some ((c.a.q.row j).leave.departure.member &&& 2#64) := by
    simp (disch := decide) only [m59,m58,m57,m56,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining,show (7:Word) = 7#64 from rfl]
  have run59 := (stepBranch (j:=86) (k:=60) e l59 108
    (.Regidx 16) (.Regidx 0) .BEQ ((c.a.q.row j).leave.departure.member &&& 2#64) (0#64) rfl rfl rfl (reg16 _ _ ((prepare_read (by decide)).trans p59_16)) rfl).1
  have test59 : BehaviourPenalty.RISCV64.branchTaken .BEQ ((c.a.q.row j).leave.departure.member &&& 2#64) (0#64) = true := by
    exact beq_iff_eq.mpr bits
  rw [test59] at run59
  let m86 := redirect c.base 59 86 m59
  obtain ⟨h59,l86⟩ := l59.taken (j:=86) e run59
  have r59 : Recorded c (event c.base 59) m59 m86 := h59.recorded rfl
  refine ⟨m86,?_,⟨⟨⟨⟨l86.stable,h.frame,h.saved⟩,l86.pc,?_⟩,h.rack,?_,?_,?_⟩,prior⟩⟩
  · exact (r56 (r57 (r58 (r59 (.done _)))))
  all_goals simp (disch := decide) only [m86,m59,m58,m57,m56,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining,id,cellNext,indexStep]

end Libp2p.OnUnsubscribe.RISCV64
