import Proofs.CtlPruneRISCV64Leave
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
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
variable {pos i : Nat}

structure Returning (c : Call) (p : Mapping) (s t : Machine) (pos : Nat) (dest : Word) : Prop extends
    At c p s t (c.base+396) pos (fields c.a.q) dest where
  output : Output .riscv64 c.a (view p t).read64

theorem protect (e : Boundary c p s) (h : Waiting c p s t pos i)
    (found : CtlPrune.target c.a.q = some i) :
    Slots c s ((view p t).write64 (c.a.cell i+16) (deadline c.a.q)) pos (fields c.a.q) (c.a.cell i) := by
  apply h.saved.keep
  intro x k y hy
  exact Except.store _ _ _ _ (fun inc => shield e k hy (.inr ⟨i,found,.inl inc⟩))

theorem longBackoff (e : Boundary c p s) (h : Waiting c p s t pos i)
    (found : CtlPrune.target c.a.q = some i)
    (test : ¬ (c.a.q.row i).backoff < deadline c.a.q) :
    ∃ u, Segment c.base c.caller t (timeoutEvents c i) u ∧ Returning c p s u pos (c.a.cell i) := by
  have hi := targetBound _ found
  have out := h.data.long found test
  have num : (deadline c.a.q).toNat ≤ (c.a.q.row i).backoff.toNat := by
    rw [BitVec.lt_def] at test
    omega
  let m91 := t
  have l91 : Live c p s m91 91 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p91_2 : m91.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok91 : c.access (c.frame+32) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))))⟩)
  have value91 : loadWord p m91 (c.frame+32) = c.a.cell i := by
    rw [readView];exact h.saved.cells
  let m92 := advanceRegister c.base 91 m91 .x10 (c.a.cell i)
  obtain ⟨h91,l92⟩ := l91.load (j:=92) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.cell i) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok91 (e.readAligned _ _ ok91) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p91_2)) value91 put10 rfl (by decide) rfl
  have r91 : Recorded c (event c.base 91 (some (c.frame+32,8))) m91 m92 := by
    apply h91.recorded
    change event c.base 91 ((m91.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p91_2]; rfl
  have p92_2 : m92.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m92,advance_known,advance_other,store_other,redirected,proceeded,m91,h.stack]
  have ok92 : c.access (c.frame+16) 8 := (.inl ⟨rfl,(.inl (.inr (.inl rfl)))⟩)
  have value92 : loadWord p m92 (c.frame+16) = c.a.request := by
    rw [readView];exact h.saved.request
  let m93 := advanceRegister c.base 92 m92 .x11 (c.a.request)
  obtain ⟨h92,l93⟩ := l92.load (j:=93) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok92 (e.readAligned _ _ ok92) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p92_2)) value92 put11 rfl (by decide) rfl
  have r92 : Recorded c (event c.base 92 (some (c.frame+16,8))) m92 m93 := by
    apply h92.recorded
    change event c.base 92 ((m92.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p92_2]; rfl
  have p93_11 : m93.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m93,advance_known,advance_other,store_other,redirected,proceeded,m92,m91,h.stack]
  have ok93 : c.access (c.a.request+32) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
  have value93 : loadWord p m93 (c.a.request+32) = c.a.q.now := by
    rw [readView];exact h.data.1
  let m94 := advanceRegister c.base 93 m93 .x11 (c.a.q.now)
  obtain ⟨h93,l94⟩ := l93.load (j:=94) (ptr:=c.a.request) (a:=c.a.request+32) (word:=c.a.q.now) e
    (.Regidx 11) (.Regidx 11) 32 .x11 id rfl ok93 (e.readAligned _ _ ok93) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p93_11)) value93 put11 rfl (by decide) rfl
  have r93 : Recorded c (event c.base 93 (some (c.a.request+32,8))) m93 m94 := by
    apply h93.recorded
    change event c.base 93 ((m93.regs.get? .x11).map fun a => (a+32#64,8)) = _
    rw [p93_11]; rfl
  have p94_2 : m94.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m94,advance_known,advance_other,store_other,redirected,proceeded,m93,m92,m91,h.stack]
  have ok94 : c.access (c.frame+72) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))⟩)
  have value94 : loadWord p m94 (c.frame+72) = (fields c.a.q).delay := by
    rw [readView];exact h.saved.delay
  let m95 := advanceRegister c.base 94 m94 .x12 ((fields c.a.q).delay)
  obtain ⟨h94,l95⟩ := l94.load (j:=95) (ptr:=c.frame) (a:=c.frame+72) (word:=(fields c.a.q).delay) e
    (.Regidx 2) (.Regidx 12) 72 .x12 id rfl ok94 (e.readAligned _ _ ok94) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p94_2)) value94 put12 rfl (by decide) rfl
  have r94 : Recorded c (event c.base 94 (some (c.frame+72,8))) m94 m95 := by
    apply h94.recorded
    change event c.base 94 ((m94.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p94_2]; rfl
  have p95_11 : m95.regs.get? .x11 = some (c.a.q.now) := by
    simp (disch := decide) only [m95,advance_known,advance_other,store_other,redirected,proceeded,m94,m93,m92,m91,h.stack]
  have p95_12 : m95.regs.get? .x12 = some ((fields c.a.q).delay) := by
    simp (disch := decide) only [m95,advance_known,advance_other,store_other,redirected,proceeded,m94,m93,m92,m91,h.stack]
  have ex95 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 95 m95) _ (.Regidx 11) (.Regidx 12) (.Regidx 11) .ADD (c.a.q.now) ((fields c.a.q).delay)
    (reg11 _ _ ((prepare_read (by decide)).trans p95_11)) (reg12 _ _ ((prepare_read (by decide)).trans p95_12)) (put11 _ _)
  let m96 := advanceRegister c.base 95 m95 .x11 (deadline c.a.q)
  obtain ⟨h95,l96⟩ := l95.writeReg (j:=96) e .x11 (deadline c.a.q) rfl (by decide) rfl ex95
  have r95 : Recorded c (event c.base 95) m95 m96 := h95.recorded rfl
  have p96_10 : m96.regs.get? .x10 = some (c.a.cell i) := by
    simp (disch := decide) only [m96,advance_known,advance_other,store_other,redirected,proceeded,m95,m94,m93,m92,m91,h.stack]
  have ok96 : c.access (c.a.cell i+16) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr ⟨i,hi,(.inr (.inr (.inr rfl)))⟩))))))⟩)
  have value96 : loadWord p m96 (c.a.cell i+16) = (c.a.q.row i).backoff := by
    rw [readView];exact (h.data.2 i hi).2.2.2
  let m97 := advanceRegister c.base 96 m96 .x12 ((c.a.q.row i).backoff)
  obtain ⟨h96,l97⟩ := l96.load (j:=97) (ptr:=c.a.cell i) (a:=c.a.cell i+16) (word:=(c.a.q.row i).backoff) e
    (.Regidx 10) (.Regidx 12) 16 .x12 id rfl ok96 (e.readAligned _ _ ok96) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p96_10)) value96 put12 rfl (by decide) rfl
  have r96 : Recorded c (event c.base 96 (some (c.a.cell i+16,8))) m96 m97 := by
    apply h96.recorded
    change event c.base 96 ((m96.regs.get? .x10).map fun a => (a+16#64,8)) = _
    rw [p96_10]; rfl
  have p97_12 : m97.regs.get? .x12 = some ((c.a.q.row i).backoff) := by
    simp (disch := decide) only [m97,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,show (7:Word) = 7#64 from rfl]
  have p97_11 : m97.regs.get? .x11 = some (deadline c.a.q) := by
    simp (disch := decide) only [m97,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,show (7:Word) = 7#64 from rfl]
  have run97 := (stepBranch (j:=99) (k:=98) e l97 8
    (.Regidx 12) (.Regidx 11) .BGEU ((c.a.q.row i).backoff) (deadline c.a.q) rfl rfl rfl (reg12 _ _ ((prepare_read (by decide)).trans p97_12)) (reg11 _ _ ((prepare_read (by decide)).trans p97_11))).1
  have test97 : BehaviourPenalty.RISCV64.branchTaken .BGEU ((c.a.q.row i).backoff) (deadline c.a.q) = true := by
    change decide (Int.ofNat (deadline c.a.q).toNat ≤ Int.ofNat (c.a.q.row i).backoff.toNat) = _; exact decide_eq_true (Int.ofNat_le.mpr num)
  rw [test97] at run97
  let m99 := redirect c.base 97 99 m97
  obtain ⟨h97,l99⟩ := l97.taken (j:=99) e run97
  have r97 : Recorded c (event c.base 97) m97 m99 := h97.recorded rfl
  have frame : Same c p s m99 := h.frame
  have mem : view p m99 = view p t := rfl
  refine ⟨m99,(r91 (r92 (r93 (r94 (r95 (r96 (r97 (.done _)))))))),⟨⟨⟨l99.stable,frame,by rw [mem];exact h.saved⟩,l99.pc,?_⟩,
    by rw [mem];exact out⟩⟩
  simp (disch := decide) only [m99,m97,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack]

theorem shortBackoff (e : Boundary c p s) (h : Waiting c p s t pos i)
    (found : CtlPrune.target c.a.q = some i)
    (test : (c.a.q.row i).backoff < deadline c.a.q) :
    ∃ u, Segment c.base c.caller t (timeoutEvents c i ++ extendEvents c i) u ∧ Returning c p s u pos (c.a.cell i) := by
  have hi := targetBound _ found
  have out := h.data.short e.geometry found test
  have num : ¬ (deadline c.a.q).toNat ≤ (c.a.q.row i).backoff.toNat := by
    rw [BitVec.lt_def] at test
    omega
  let m91 := t
  have l91 : Live c p s m91 91 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p91_2 : m91.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok91 : c.access (c.frame+32) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))))⟩)
  have value91 : loadWord p m91 (c.frame+32) = c.a.cell i := by
    rw [readView];exact h.saved.cells
  let m92 := advanceRegister c.base 91 m91 .x10 (c.a.cell i)
  obtain ⟨h91,l92⟩ := l91.load (j:=92) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.cell i) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok91 (e.readAligned _ _ ok91) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p91_2)) value91 put10 rfl (by decide) rfl
  have r91 : Recorded c (event c.base 91 (some (c.frame+32,8))) m91 m92 := by
    apply h91.recorded
    change event c.base 91 ((m91.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p91_2]; rfl
  have p92_2 : m92.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m92,advance_known,advance_other,store_other,redirected,proceeded,m91,h.stack]
  have ok92 : c.access (c.frame+16) 8 := (.inl ⟨rfl,(.inl (.inr (.inl rfl)))⟩)
  have value92 : loadWord p m92 (c.frame+16) = c.a.request := by
    rw [readView];exact h.saved.request
  let m93 := advanceRegister c.base 92 m92 .x11 (c.a.request)
  obtain ⟨h92,l93⟩ := l92.load (j:=93) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok92 (e.readAligned _ _ ok92) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p92_2)) value92 put11 rfl (by decide) rfl
  have r92 : Recorded c (event c.base 92 (some (c.frame+16,8))) m92 m93 := by
    apply h92.recorded
    change event c.base 92 ((m92.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p92_2]; rfl
  have p93_11 : m93.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m93,advance_known,advance_other,store_other,redirected,proceeded,m92,m91,h.stack]
  have ok93 : c.access (c.a.request+32) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
  have value93 : loadWord p m93 (c.a.request+32) = c.a.q.now := by
    rw [readView];exact h.data.1
  let m94 := advanceRegister c.base 93 m93 .x11 (c.a.q.now)
  obtain ⟨h93,l94⟩ := l93.load (j:=94) (ptr:=c.a.request) (a:=c.a.request+32) (word:=c.a.q.now) e
    (.Regidx 11) (.Regidx 11) 32 .x11 id rfl ok93 (e.readAligned _ _ ok93) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p93_11)) value93 put11 rfl (by decide) rfl
  have r93 : Recorded c (event c.base 93 (some (c.a.request+32,8))) m93 m94 := by
    apply h93.recorded
    change event c.base 93 ((m93.regs.get? .x11).map fun a => (a+32#64,8)) = _
    rw [p93_11]; rfl
  have p94_2 : m94.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m94,advance_known,advance_other,store_other,redirected,proceeded,m93,m92,m91,h.stack]
  have ok94 : c.access (c.frame+72) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))⟩)
  have value94 : loadWord p m94 (c.frame+72) = (fields c.a.q).delay := by
    rw [readView];exact h.saved.delay
  let m95 := advanceRegister c.base 94 m94 .x12 ((fields c.a.q).delay)
  obtain ⟨h94,l95⟩ := l94.load (j:=95) (ptr:=c.frame) (a:=c.frame+72) (word:=(fields c.a.q).delay) e
    (.Regidx 2) (.Regidx 12) 72 .x12 id rfl ok94 (e.readAligned _ _ ok94) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p94_2)) value94 put12 rfl (by decide) rfl
  have r94 : Recorded c (event c.base 94 (some (c.frame+72,8))) m94 m95 := by
    apply h94.recorded
    change event c.base 94 ((m94.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p94_2]; rfl
  have p95_11 : m95.regs.get? .x11 = some (c.a.q.now) := by
    simp (disch := decide) only [m95,advance_known,advance_other,store_other,redirected,proceeded,m94,m93,m92,m91,h.stack]
  have p95_12 : m95.regs.get? .x12 = some ((fields c.a.q).delay) := by
    simp (disch := decide) only [m95,advance_known,advance_other,store_other,redirected,proceeded,m94,m93,m92,m91,h.stack]
  have ex95 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 95 m95) _ (.Regidx 11) (.Regidx 12) (.Regidx 11) .ADD (c.a.q.now) ((fields c.a.q).delay)
    (reg11 _ _ ((prepare_read (by decide)).trans p95_11)) (reg12 _ _ ((prepare_read (by decide)).trans p95_12)) (put11 _ _)
  let m96 := advanceRegister c.base 95 m95 .x11 (deadline c.a.q)
  obtain ⟨h95,l96⟩ := l95.writeReg (j:=96) e .x11 (deadline c.a.q) rfl (by decide) rfl ex95
  have r95 : Recorded c (event c.base 95) m95 m96 := h95.recorded rfl
  have p96_10 : m96.regs.get? .x10 = some (c.a.cell i) := by
    simp (disch := decide) only [m96,advance_known,advance_other,store_other,redirected,proceeded,m95,m94,m93,m92,m91,h.stack]
  have ok96 : c.access (c.a.cell i+16) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr ⟨i,hi,(.inr (.inr (.inr rfl)))⟩))))))⟩)
  have value96 : loadWord p m96 (c.a.cell i+16) = (c.a.q.row i).backoff := by
    rw [readView];exact (h.data.2 i hi).2.2.2
  let m97 := advanceRegister c.base 96 m96 .x12 ((c.a.q.row i).backoff)
  obtain ⟨h96,l97⟩ := l96.load (j:=97) (ptr:=c.a.cell i) (a:=c.a.cell i+16) (word:=(c.a.q.row i).backoff) e
    (.Regidx 10) (.Regidx 12) 16 .x12 id rfl ok96 (e.readAligned _ _ ok96) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p96_10)) value96 put12 rfl (by decide) rfl
  have r96 : Recorded c (event c.base 96 (some (c.a.cell i+16,8))) m96 m97 := by
    apply h96.recorded
    change event c.base 96 ((m96.regs.get? .x10).map fun a => (a+16#64,8)) = _
    rw [p96_10]; rfl
  have p97_12 : m97.regs.get? .x12 = some ((c.a.q.row i).backoff) := by
    simp (disch := decide) only [m97,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,show (7:Word) = 7#64 from rfl]
  have p97_11 : m97.regs.get? .x11 = some (deadline c.a.q) := by
    simp (disch := decide) only [m97,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,show (7:Word) = 7#64 from rfl]
  have run97 := (stepBranch (j:=99) (k:=98) e l97 8
    (.Regidx 12) (.Regidx 11) .BGEU ((c.a.q.row i).backoff) (deadline c.a.q) rfl rfl rfl (reg12 _ _ ((prepare_read (by decide)).trans p97_12)) (reg11 _ _ ((prepare_read (by decide)).trans p97_11))).1
  have test97 : BehaviourPenalty.RISCV64.branchTaken .BGEU ((c.a.q.row i).backoff) (deadline c.a.q) = false := by
    change decide (Int.ofNat (deadline c.a.q).toNat ≤ Int.ofNat (c.a.q.row i).backoff.toNat) = _; exact decide_eq_false (fun ht => num (Int.ofNat_le.mp ht))
  rw [test97] at run97
  let m98 := proceed c.base 97 m97
  obtain ⟨h97,l98⟩ := l97.fall (j:=98) e rfl run97
  have r97 : Recorded c (event c.base 97) m97 m98 := h97.recorded rfl
  have p98_10 : m98.regs.get? .x10 = some (c.a.cell i) := by
    simp (disch := decide) only [m98,advance_known,advance_other,store_other,redirected,proceeded,m97,m96,m95,m94,m93,m92,m91,h.stack]
  have p98_11 : m98.regs.get? .x11 = some (deadline c.a.q) := by
    simp (disch := decide) only [m98,advance_known,advance_other,store_other,redirected,proceeded,m97,m96,m95,m94,m93,m92,m91,h.stack]
  have ok98 : c.writable (c.a.cell i+16) := (.inr ⟨i,found,rfl⟩)
  let m99 := storeAdvanced p c.base 98 m98 (c.a.cell i+16) (deadline c.a.q)
  obtain ⟨h98,l99⟩ := l98.store (j:=99) (ptr:=c.a.cell i) (a:=c.a.cell i+16) (word:=deadline c.a.q) e
    (.Regidx 11) (.Regidx 10) 16 rfl ok98 (e.writeAligned _ ok98) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p98_10)) (reg11 _ _ ((prepare_read (by decide)).trans p98_11)) rfl
  have r98 : Recorded c (event c.base 98 (some (c.a.cell i+16,8))) m98 m99 := by
    apply h98.recorded
    change event c.base 98 ((m98.regs.get? .x10).map fun a => (a+16#64,8)) = _
    rw [p98_10]; rfl
  have frame : Same c p s m99 := store_frame (t:=m98) (b:=c.base) (i:=98) (v:=deadline c.a.q) e h.frame ok98
  have mem : view p m99 = (view p t).write64 (c.a.cell i+16) (deadline c.a.q) := store_view e _ _ _ _ _
  refine ⟨m99,(r91 (r92 (r93 (r94 (r95 (r96 (r97 (r98 (.done _))))))))),⟨⟨⟨l99.stable,frame,by rw [mem];exact protect e h found⟩,l99.pc,?_⟩,
    by rw [mem];exact out⟩⟩
  simp (disch := decide) only [m99,m98,m97,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.CtlPrune.RISCV64
