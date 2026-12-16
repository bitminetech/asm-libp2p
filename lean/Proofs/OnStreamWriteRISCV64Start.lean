import Proofs.OnStreamWriteRISCV64Branch
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c) u ∧ Stable p s u ∧
      Args c u (c.base-64) (c.base+32) (c.request+16) (c.frame+56) ∧
      u.mem = (spills c p s).mem := by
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
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl rfl) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have ptr2 : m2.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,e.statePtr,e.requestPtr,e.actionPtr]
  have val2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,e.statePtr,e.requestPtr,e.actionPtr]
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+16) (c.state)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=c.state) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 10) (.Regidx 2) 16 rfl (.inr (.inl rfl) : c.writable (c.frame+16)) (alignWrite e (.inr (.inl rfl) : c.writable (c.frame+16))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg10 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+16,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr2]; rfl
  have ptr3 : m3.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,e.statePtr,e.requestPtr,e.actionPtr]
  have val3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,e.statePtr,e.requestPtr,e.actionPtr]
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+24) (c.request)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=c.request) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 11) (.Regidx 2) 24 rfl (.inr (.inr (.inl rfl)) : c.writable (c.frame+24)) (alignWrite e (.inr (.inr (.inl rfl)) : c.writable (c.frame+24))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg11 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+24,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr3]; rfl
  have ptr4 : m4.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,e.statePtr,e.requestPtr,e.actionPtr]
  have val4 : m4.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,e.statePtr,e.requestPtr,e.actionPtr]
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+32) (c.actions)
  obtain ⟨h4,l5⟩ := l4.store (j:=5) (word:=c.actions) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 12) (.Regidx 2) 32 rfl (.inr (.inr (.inr (.inl rfl))) : c.writable (c.frame+32)) (alignWrite e (.inr (.inr (.inr (.inl rfl))) : c.writable (c.frame+32))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr4))
    (reg12 _ _ ((prepare_read (by decide)).trans val4)) rfl
  have r4 : Recorded c (event c.base 4 (some (c.frame+32,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr4]; rfl
  have src5 : m5.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 5 m5) _ (.Regidx 11) (.Regidx 11) 16 _
    (reg11 _ _ ((prepare_read (by decide)).trans src5)) (put11 _ _)
  let m6 := advanceRegister c.base 5 m5 .x11 (c.request+16)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x11 (c.request+16) rfl (by decide) rfl ex5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have src6 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ex6 := Observed.RISCV64.execute_addi (prepared c.base 6 m6) _ (.Regidx 2) (.Regidx 12) 56 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src6)) (put12 _ _)
  let m7 := advanceRegister c.base 6 m6 .x12 (c.frame+56)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x12 (c.frame+56) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  let m8 := enterLookup c.base m7
  obtain ⟨h7,stable⟩ := transferLookup e l7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have atCall : Args c m8 (c.base-64) (c.base+32) (c.request+16) (c.frame+56) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · unfold m8; rw [enterLookup,read_put_other _ _ _ _ (by decide),read_put,linkLookup]
    all_goals simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,e.statePtr,e.requestPtr,e.actionPtr]
  exact ⟨m8,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (.done _)))))))),stable,atCall,rfl⟩

end Libp2p.OnStreamWrite.RISCV64
