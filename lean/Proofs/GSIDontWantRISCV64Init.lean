import Proofs.GSIDontWantRISCV64Ready
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


variable {cur cell count : Word} {x : Entry} {m : Machine} {n : Nat}

theorem cutoff (e : Boundary c p s) (l6 : Live c p s t 6) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (th : t.regs.get? .x15 = some c.q.threshold) :
    ∃ u, Segment c.base c.caller t (thresholdPath c) u ∧
      Live c p s u (if c.q.length.toNat < c.q.threshold.toNat then 52 else 8) ∧
      u.mem = (spills c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request := by
  let m6 := t
  have spill : Delta p c.localMem.Contains s m6 := (spillChange e).same mem
  have ptr6 : m6.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,th,BitVec.add_zero] <;> rfl
  have ok6 : c.readable (c.request) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read6 : loadWord p m6 (c.request) = c.q.length := by
    have h := requestAt e (spill.widen (fun _ h => .inl h)) 0 (by decide)
    simp [word] at h
    exact h.trans e.fields.2.1
  let m7 := advanceRegister c.base 6 m6 .x16 (c.q.length)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.request) (a:=c.request) (word:=c.q.length) e
    (.Regidx 11) (.Regidx 16) 0 .x16 id rfl ok6 (alignRead e ok6) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr6))
    read6 put16 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.request,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr6]; simp
  have bl : m7.regs.get? .x16 = some (c.q.length) := by
    simp (disch := decide) only [m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,th,BitVec.add_zero] <;> rfl
  have br : m7.regs.get? .x15 = some (c.q.threshold) := by
    simp (disch := decide) only [m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,th,BitVec.add_zero] <;> rfl
  let m8 := go c.base 7 52 m7 (c.q.length.toNat < c.q.threshold.toNat)
  obtain ⟨h7,l8⟩ := l7.choose (j:=52) (k:=8) e rfl (c.q.length.toNat < c.q.threshold.toNat) (branch7 e l7 bl br)
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  refine ⟨m8,r6 (r7 (.done _)),l8,(go_mem _ _ _ _ _).trans mem,?_,?_,?_⟩
  · simp (disch := decide) only [m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,th,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,th,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m8,m7,m6,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,th,BitVec.add_zero] <;> rfl

theorem prepareLoop (e : Boundary c p s) (l8 : Live c p s t 8) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) :
    ∃ u, Segment c.base c.caller t (beginScanPath c) u ∧ Live c p s u 11 ∧
      u.mem = (spills c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some (word c.q.rows.length) ∧ u.regs.get? .x13 = some c.q.start ∧ u.regs.get? .x14 = some c.q.first := by
  let m8 := t
  have spill : Delta p c.localMem.Contains s m8 := (spillChange e).same mem
  have ptr8 : m8.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  have ok8 : c.readable (c.state+1336) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read8 : loadWord p m8 (c.state+1336) = word c.q.rows.length := by
    exact (readFixed e 1336 (by decide) spill).trans e.fields.2.2.2.1
  let m9 := advanceRegister c.base 8 m8 .x12 (word c.q.rows.length)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.state) (a:=c.state+1336) (word:=word c.q.rows.length) e
    (.Regidx 10) (.Regidx 12) 1336 .x12 id rfl ok8 (alignRead e ok8) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put12 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.state+1336,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x10).map (fun y => (y + (1336#64),8))) = _
    rw [ptr8]; rfl
  have ptr9 : m9.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  have ok9 : c.readable (c.state+1328) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read9 : loadWord p m9 (c.state+1328) = c.q.start := by
    exact (readFixed e 1328 (by decide) (spill.same rfl)).trans e.fields.2.2.1
  let m10 := advanceRegister c.base 9 m9 .x13 (c.q.start)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.state) (a:=c.state+1328) (word:=c.q.start) e
    (.Regidx 10) (.Regidx 13) 1328 .x13 id rfl ok9 (alignRead e ok9) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr9))
    read9 put13 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.state+1328,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x10).map (fun y => (y + (1328#64),8))) = _
    rw [ptr9]; rfl
  have ptr10 : m10.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  have ok10 : c.readable (c.request+16) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have read10 : loadWord p m10 (c.request+16) = c.q.first := by
    exact (requestAt e ((spill.same rfl).widen (fun _ h => .inl h)) 16 (by decide)).trans e.fields.2.2.2.2.1
  let m11 := advanceRegister c.base 10 m10 .x14 (c.q.first)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.request) (a:=c.request+16) (word:=c.q.first) e
    (.Regidx 11) (.Regidx 14) 16 .x14 id rfl ok10 (alignRead e ok10) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr10))
    read10 put14 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.request+16,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr10]; rfl
  refine ⟨m11,r8 (r9 (r10 (.done _))),l11,mem,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m11,m10,m9,m8,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
