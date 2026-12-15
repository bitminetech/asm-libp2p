import Proofs.ConnFreeRISCV64Frame

noncomputable section
namespace Libp2p.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem setup (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (before c |>.take 6) t ∧ Live c p s t 6 ∧
      t.regs.get? .x10 = some c.state ∧ t.regs.get? .x2 = some c.frame ∧
      t.regs.get? .x5 = some c.record ∧ t.regs.get? .x6 = some c.q.heap.offset ∧
      t.mem = (storeWord p (spills c p s) (c.record+128) 0).mem := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-16#12) input
  have adjust : c.stack + (-16#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let t1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have edge0 : Recorded c (event c.base 0) s t1 := first.recorded rfl
  have sp1 : t1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have val1 : t1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let t2 := storeAdvanced p c.base 1 t1 c.frame c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frame) (a := c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl rfl) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have edge1 : Recorded c (event c.base 1 (some (c.frame,8))) t1 t2 := by
    apply h1.recorded
    change event c.base 1 ((t1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have sp2 : t2.regs.get? .x2 = some c.frame :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp1


  have val2 : t2.regs.get? .x11 = some c.input :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.inputPtr)
  have request : mappedBytes (p.view t2) c.input 8 = word c.q.slot := by
    refine (mapped_equal 8 ?_).trans e.inputs.1
    intro j hj
    exact patchAway (t := s) e (.inl rfl) c.caller c.arg (fun _ h => .inr (.inr (.inl h))) _
      (region_contains_offset _ e.argValid j hj)
  let t3 := advanceRegister c.base 2 t2 .x5 (word c.q.slot)
  obtain ⟨h2,l3⟩ := l2.load (j := 3) (ptr := c.input) (a := c.input) (word := word c.q.slot)
    e (.Regidx 11) (.Regidx 5) 0 .x5 id rfl ⟨rfl,.inl rfl⟩ e.inputAligned (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans val2)) request put5 rfl (by decide) rfl
  have edge2 : Recorded c (event c.base 2 (some (c.input,8))) t2 t3 := by
    apply h2.recorded
    change event c.base 2 ((t2.regs.get? .x11).map (fun x => (x + 0#64,8))) = _
    rw [val2]; simp
  have state3 : t3.regs.get? .x10 = some c.state :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.statePtr))
  have off3 : t3.regs.get? .x5 = some (word c.q.slot) := advance_known _ _ _ _ _ (by decide)
  let t4 := advanceRegister c.base 3 t3 .x5 c.record
  obtain ⟨h3,l4⟩ := l3.writeReg (j := 4) e .x5 c.record rfl (by decide) rfl
    (ShellSize.RISCV64.execute_add _ _ _ (.Regidx 5) _ _ _
      (reg10 (prepared c.base 3 t3) _ ((prepare_read (by decide)).trans state3))
      (reg5 (prepared c.base 3 t3) _ ((prepare_read (by decide)).trans off3)) (put5 _ _))
  have edge3 : Recorded c (event c.base 3) t3 t4 := h3.recorded rfl
  have ptr4 : t4.regs.get? .x5 = some c.record := advance_known _ _ _ _ _ (by decide)
  have current : mappedBytes (p.view t4) (c.record+128) 8 = c.q.heap.offset := by
    change mappedBytes (p.view (patchWord s (p.physical c.frame) c.caller)) (c.record+128) 8 = _
    refine (mapped_outside_word p s (p.physical c.frame) c.caller (c.record+128) ?_).trans e.inputs.2.1
    intro i hi j hj eq
    have atByte : c.heap.Contains (address (c.record+128) i) := by
      rw [Call.record,←dataAddr]
      exact heapByte e (dataSlot e.valid) hi
    have same := e.injective _ _ (.inl atByte) (.inr (frameByte e hj))
      (eq.trans (e.contiguous _ (.inl rfl) _ hj).symm)
    exact e.disjoint _ atByte (same.symm ▸ frameByte e hj)
  let t5 := advanceRegister c.base 4 t4 .x6 c.q.heap.offset
  obtain ⟨h4,l5⟩ := l4.load (j := 5) (ptr := c.record) (a := c.record+128) (word := c.q.heap.offset) e
    (.Regidx 5) (.Regidx 6) 128 .x6 id rfl ⟨rfl,.inr (dataOK e)⟩ (dataAligned e) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr4)) current put6 rfl (by decide) rfl
  have edge4 : Recorded c (event c.base 4 (some (c.record+128,8))) t4 t5 := by
    apply h4.recorded
    change event c.base 4 ((t4.regs.get? .x5).map (fun x => (x + 128#64,8))) = _
    rw [ptr4]; rfl
  have ptr5 : t5.regs.get? .x5 = some c.record :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr4
  let t6 := storeAdvanced p c.base 5 t5 (c.record+128) 0
  obtain ⟨h5,l6⟩ := l5.store (j := 6) (word := 0#64) (ptr := c.record) (a := c.record+128) e
    (.Regidx 0) (.Regidx 5) 128 rfl (dataOK e) (dataAligned e) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr5)) (by rfl) rfl
  have edge5 : Recorded c (event c.base 5 (some (c.record+128,8))) t5 t6 := by
    apply h5.recorded
    change event c.base 5 ((t5.regs.get? .x5).map (fun x => (x + 128#64,8))) = _
    rw [ptr5]; rfl
  refine ⟨t6,edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (.done _)))))),l6,?_,?_,?_,?_,rfl⟩
  all_goals rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
  · rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact state3
  · rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp2
  · exact ptr5
  exact advance_known _ _ _ _ _ (by decide)

end Libp2p.ConnFree.RISCV64
