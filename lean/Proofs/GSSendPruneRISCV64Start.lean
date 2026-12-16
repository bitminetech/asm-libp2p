import Proofs.GSSendPruneRISCV64Held
noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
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



theorem beginHeader (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c) u ∧
      Counting c p s u 8 (count c.q) (count c.q+1) (spills c p s) := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-32#12) input
  have adjust : c.stack + (-32#12).signExtend 64 = c.frame := by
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
  have st := e.statePtr
  have ar := e.inputPtr
  have ptr2 : m2.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m2,m1,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,sp1]
  have src2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,st]
  have ok2 : c.writable (c.frame+8) := (.inl (.inr (.inl rfl)))
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+8) (c.state)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=c.state) (ptr:=c.frame) (a:=c.frame+8) e
    (.Regidx 10) (.Regidx 2) 8 rfl ok2 (alignWrite e ok2) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg10 _ _ ((prepare_read (by decide)).trans src2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+8,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [ptr2]; rfl
  have ptr3 : m3.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m3,m2,m1,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,sp1]
  have src3 : m3.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m3,m2,m1,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,ar]
  have ok3 : c.writable (c.frame+16) := (.inl (.inr (.inr rfl)))
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+16) (c.input)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=c.input) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 11) (.Regidx 2) 16 rfl ok3 (alignWrite e ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg11 _ _ ((prepare_read (by decide)).trans src3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+16,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [ptr3]; rfl
  have mem4 : m4.mem = (spills c p s).mem := rfl
  have field : loadWord p m4 (c.input+48) = c.q.topic := by
    rw [sameRead p mem4]
    exact initialTopic e
  have p4 : m4.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m4,m3,m2,m1,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,ar]
  have ok4 : c.readable (c.input+48) 8 := ⟨rfl,(.inr (.inr (.inl rfl)))⟩
  let m5 := advanceRegister c.base 4 m4 .x12 (c.q.topic)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.input) (a:=c.input+48) (word:=c.q.topic) e
    (.Regidx 11) (.Regidx 12) 48 .x12 id rfl ok4 (alignRead e ok4) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p4)) field put12 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.input+48,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x11).map (fun x => (x + (48#64),8))) = _
    rw [p4]; rfl
  have v5 : m5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,st]
  have off : m5.regs.get? .x12 = some (c.q.topic) := advance_known _ _ _ _ _ (by decide)
  have add5 := Observed.RISCV64.execute_add (prepared c.base 5 m5) _
    (.Regidx 12) (.Regidx 10) (.Regidx 12) (c.state) (c.q.topic)
    (reg10 _ _ ((prepare_read (by decide)).trans v5))
    (reg12 _ _ ((prepare_read (by decide)).trans off)) (put12 _ _)
  let m6 := advanceRegister c.base 5 m5 .x12 (topicSlot c.state c.q)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x12 (topicSlot c.state c.q) rfl (by decide) rfl add5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have field6 : loadWord p m6 (topicSlot c.state c.q+16) = count c.q := by
    rw [sameRead p (show m6.mem = (spills c p s).mem from mem4)]
    exact initialLength e
  have p6 : m6.regs.get? .x12 = some (topicSlot c.state c.q) := advance_known _ _ _ _ _ (by decide)
  have ok6 : c.readable (topicSlot c.state c.q+16) 8 := ⟨rfl,(.inl (.inr (.inr ⟨_,topicSlotWord e,topicLoc c⟩)))⟩
  let m7 := advanceRegister c.base 6 m6 .x12 (count c.q)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+16) (word:=count c.q) e
    (.Regidx 12) (.Regidx 12) 16 .x12 id rfl ok6 (alignRead e ok6) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p6)) field6 put12 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (topicSlot c.state c.q+16,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x12).map (fun x => (x + (16#64),8))) = _
    rw [p6]; rfl
  have v7 : m7.regs.get? .x12 = some (count c.q) := advance_known _ _ _ _ _ (by decide)
  have add7 := Observed.RISCV64.execute_addi (prepared c.base 7 m7) _
    (.Regidx 12) (.Regidx 13) (1) (count c.q) (reg12 _ _ ((prepare_read (by decide)).trans v7)) (put13 _ _)
  let m8 := advanceRegister c.base 7 m7 .x13 (count c.q+1)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x13 (count c.q+1) rfl (by decide) rfl add7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  refine ⟨m8,r0 ( r1 ( r2 ( r3 ( r4 ( r5 ( r6 ( r7 ( .done _)))))))),⟨l8,?_, ?_, ?_, ?_, ?_, mem4⟩⟩
  all_goals simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,go_other,proceeded,redirected,advance_other,store_other,advance_known,sp1,st,ar]

end Libp2p.GSSendPrune.RISCV64
