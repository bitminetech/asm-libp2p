import Proofs.StreamResetRISCV64Frame
import Proofs.StreamResetRISCV64Branch

noncomputable section
namespace Libp2p.StreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem fieldWrite (e : Boundary c p s) (i : Nat) (a : i % 8 = 0) (hi : i ≤ 104) :
    c.writable (c.record + word i) := by
  unfold Call.record
  rw [←fieldAddr]
  exact stateWrite (fieldSlot e.valid i a hi)

theorem fieldAlign (e : Boundary c p s) (i : Nat) (a : i % 8 = 0) :
    (c.record + word i).toNat % 8 = 0 :=
  aligned_offset _ i (aligned_offset _ _ e.stateAligned e.valid.aligned) a

theorem inputRead (e : Boundary c p s) {a : Address} (w : c.writable a) (t : Machine) (x : Word) :
    loadWord p (storeWord p t a x) c.input = loadWord p t c.input := by
  apply mapped_outside_word
  intro i hi j hj eq
  have inside : c.arg.Contains (address c.input i) := region_contains_offset _ e.argValid _ hi
  exact e.apart _ (wordOwned e w j hj) _ (.inr (.inr (.inl inside))) (eq.trans (e.contiguous _ w j hj).symm)

theorem setup (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (entry c) t ∧ ReadyAt c p s t c.q.nodes ∧
      t.mem = (spills c p s).mem := by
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


  have val2 : t2.regs.get? .x10 = some c.state :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.statePtr)
  let t3 := storeAdvanced p c.base 2 t2 (c.frame+8) c.state
  obtain ⟨h2,l3⟩ := l2.store (j := 3) (word := c.state) (ptr := c.frame) (a := c.frame+8) e
    (.Regidx 10) (.Regidx 2) 8 rfl (.inr (.inr (.inl rfl)))
    (aligned_offset _ 8 (frame_aligned e.stackAligned) (by decide)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp2))
    (reg10 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have edge2 : Recorded c (event c.base 2 (some (c.frame+8,8))) t2 t3 := by
    apply h2.recorded
    change event c.base 2 ((t2.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [sp2]; rfl
  have in3 : t3.regs.get? .x11 = some c.input := by
    unfold t3 t2 t1
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide),advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.inputPtr
  have val3 : loadWord p t3 c.input = word c.q.slot :=
    (inputRead e (a:=c.frame+8) (.inr (.inr (.inl rfl))) (storeWord p s c.frame c.caller) c.state).trans
      ((inputRead e (a:=c.frame) (.inl rfl) s c.caller).trans e.inputs.1)
  let t4 := advanceRegister c.base 3 t3 .x12 (word c.q.slot)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.input) (a:=c.input) (word:=word c.q.slot) e
    (.Regidx 11) (.Regidx 12) 0 .x12 id rfl ⟨rfl,.inl rfl⟩ e.inputAligned (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans in3)) val3 put12 rfl (by decide) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.input,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x11).map (fun x => (x + 0#64,8))) = _
    rw [in3]; simp
  have state4 : t4.regs.get? .x10 = some c.state := by
    unfold t4 t3
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide)]; exact val2
  have off4 : t4.regs.get? .x12 = some (word c.q.slot) := advance_known _ _ _ _ _ (by decide)
  let t5 := advanceRegister c.base 4 t4 .x12 c.record
  have ex4 := ShellSize.RISCV64.execute_add (prepared c.base 4 t4) (.Regidx 10) (.Regidx 12) (.Regidx 12)
    c.state (word c.q.slot) _ (reg10 _ _ ((prepare_read (by decide)).trans state4))
    (reg12 _ _ ((prepare_read (by decide)).trans off4)) (put12 _ _)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x12 c.record rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  have st5 : t5.regs.get? .x12 = some c.record := advance_known _ _ _ _ _ (by decide)
  have sp5 : t5.regs.get? .x2 = some c.frame := by
    unfold t5 t4 t3
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact sp2
  let t6 := storeAdvanced p c.base 5 t5 (c.frame+24) c.record
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (word:=c.record) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 12) (.Regidx 2) 24 rfl (.inr (.inr (.inr (.inl rfl))))
    (aligned_offset _ 24 (frame_aligned e.stackAligned) (by decide)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp5))
    (reg12 _ _ ((prepare_read (by decide)).trans st5)) rfl
  have edge5 : Recorded c (event c.base 5 (some (c.frame+24,8))) t5 t6 := by
    apply h5.recorded
    change event c.base 5 ((t5.regs.get? .x2).map (fun x => (x + 24#64,8))) = _
    rw [sp5]; rfl
  obtain ⟨ah,f,lr,ptr,recPtr⟩ := initial e
  have mm : t6.mem = (spills c p s).mem := rfl
  have rd := sameRead p mm
  refine ⟨t6,edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (.done _)))))),⟨l6,?_,?_,?_,?_,?_,?_,?_,?_⟩,mm⟩
  · exact (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans st5
  · unfold t6 t5
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact state4
  · exact (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp5
  · rw [rd]; exact ah
  · intro a ha; rw [mm]; exact f a ha
  · rw [rd]; exact lr
  · rw [rd]; exact ptr
  rw [rd]; exact recPtr
end Libp2p.StreamReset.RISCV64
