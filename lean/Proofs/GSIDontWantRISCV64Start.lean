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

theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (startPath c) u ∧
      Live c p s u (if c.q.threshold = 0#64 then 52 else 6) ∧
      u.mem = (spills c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x15 = some c.q.threshold := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-80#12) input
  have adjust : c.stack + (-80#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have sp1 : m1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have val1 : m1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let m2 := storeAdvanced p c.base 1 m1 c.frame c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frame) (a := c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl (.inl rfl)) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have ptr2 : m2.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,BitVec.add_zero]
  have val2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,BitVec.add_zero]
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+16) (c.state)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=c.state) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 10) (.Regidx 2) 16 rfl (.inl (.inr (.inl rfl)) : c.writable (c.frame+16)) (alignWrite e (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg10 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+16,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr2]; rfl
  have ptr3 : m3.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,BitVec.add_zero]
  have val3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,BitVec.add_zero]
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+24) (c.request)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=c.request) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 11) (.Regidx 2) 24 rfl (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24)) (alignWrite e (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg11 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+24,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr3]; rfl
  have spill : Delta p c.localMem.Contains s m4 := (spillChange e).same rfl
  have ptr4 : m4.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,e.statePtr,e.requestPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  have ok4 : c.readable (c.state+1168) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read4 : loadWord p m4 (c.state+1168) = c.q.threshold := by
    exact (readFixed e 1168 (by decide) spill).trans e.fields.1
  let m5 := advanceRegister c.base 4 m4 .x15 (c.q.threshold)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.state) (a:=c.state+1168) (word:=c.q.threshold) e
    (.Regidx 10) (.Regidx 15) 1168 .x15 id rfl ok4 (alignRead e ok4) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr4))
    read4 put15 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.state+1168,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x10).map (fun y => (y + (1168#64),8))) = _
    rw [ptr4]; rfl
  have bl : m5.regs.get? .x15 = some (c.q.threshold) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,e.statePtr,e.requestPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  let m6 := go c.base 5 52 m5 (c.q.threshold = 0#64)
  obtain ⟨h5,l6⟩ := l5.choose (j:=52) (k:=6) e rfl (c.q.threshold = 0#64) (branch5 e l5 bl)
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  refine ⟨m6,r0 (r1 (r2 (r3 (r4 (r5 (.done _)))))),l6,go_mem _ _ _ _ _,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,e.statePtr,e.requestPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,e.statePtr,e.requestPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,e.statePtr,e.requestPtr,e.stackPtr,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,e.statePtr,e.requestPtr,e.stackPtr,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
