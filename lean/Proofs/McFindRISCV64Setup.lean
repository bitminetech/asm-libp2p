import Proofs.McFindRISCV64Ops

noncomputable section
namespace Libp2p.McFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg11 reg12 put5 put6 put7 put11 put12)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def Recorded (c : Call) (o : Observation) (t u : Machine) : Prop :=
  ∀ {es v}, Segment c.base c.caller u es v → Segment c.base c.caller t (o::es) v

theorem Edge.recorded {i : Fin 19} {data : Option (Address × Nat)}
    (h : Edge c i t u) (obs : observe c.base (siteAt i) t = event c.base i data) :
    Recorded c (event c.base i data) t u := by
  rw [← obs]
  exact h

theorem stackAligned (e : Boundary c p s) (i : Nat) (hi : i % 8 = 0) :
    (c.slot i).toNat % 8 = 0 := aligned_offset _ _ (frame_aligned e.stackAligned) hi

theorem transfer (e : Boundary c p s) (l : Live c p s t 4) :
    Edge c 4 t (enterLeaf c.base t) ∧ Stable p s (enterLeaf c.base t) := by
  have prep : Stable p s (prepared c.base 4 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 4 t).regs.get? .PC = some (sitePC c.base 4) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 4 + (-1448#21).signExtend 64 = leaf c.base := by
    change c.base + 8#64 + (-1448#64) = c.base - 1440#64
    bv_omega
  have even : Sail.BitVec.access (sitePC c.base 4 + (-1448#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    rw [leaf,BitVec.sub_eq_add_neg]
    change Sail.BitVec.access (c.base + BitVec.ofNat 64 (2^64 - 1440)) 0 = _
    exact VarintLength.RISCV64.aligned_offset _ e.even _ (by decide)
  have ex := execute_call (prepared c.base 4 t) (sitePC c.base 4) (sequentialTarget c.base 4)
    (-1448#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAddress (b : Address) : sequentialTarget b 4 = b+12 := by
  change b + 8#64 + 4#64 = b + 12#64
  rw [BitVec.add_assoc]; rfl

theorem enter_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterLeaf b s).regs.get? r = s.regs.get? r := by
  rw [enterLeaf,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem setup (e : Boundary c p s) : ∃ t, Staged c p s t := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-32#12) input
  have adjust : c.stack + (-32#12).signExtend 64 = c.frameBase := by
    rw [Call.frameBase,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let t1 := advanceRegister c.base 0 s .x2 c.frameBase
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frameBase rfl (by decide) rfl ex
  have edge0 : Recorded c (event c.base 0) s t1 := first.recorded rfl
  have sp1 : t1.regs.get? .x2 = some c.frameBase := advance_known _ _ _ _ _ (by decide)
  have val1 : t1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let t2 := storeAdvanced p c.base 1 t1 (c.slot 0) c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frameBase) (a := c.slot 0) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl (slot0 c)) (stackAligned e 0 (by decide)) rfl
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have edge1 : Recorded c (event c.base 1 (some (c.slot 0,8))) t1 t2 := by
    apply h1.recorded
    change event c.base 1 ((t1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; rfl
  have sp2 : t2.regs.get? .x2 = some c.frameBase :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp1
  have val2 : t2.regs.get? .x11 = some c.input := by
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.inputPtr
  let t3 := storeAdvanced p c.base 2 t2 (c.slot 8) c.input
  obtain ⟨h2,l3⟩ := l2.store (j := 3) (word := c.input) (ptr := c.frameBase) (a := c.slot 8) e
    (.Regidx 11) (.Regidx 2) 8 rfl (.inl (slot8 c)) (stackAligned e 8 (by decide)) rfl
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp2))
    (reg11 _ _ (by rw [prepare_read (by decide)]; exact val2)) rfl
  have edge2 : Recorded c (event c.base 2 (some (c.slot 8,8))) t2 t3 := by
    apply h2.recorded
    change event c.base 2 ((t2.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [sp2]; rfl
  have sp3 : t3.regs.get? .x2 = some c.frameBase :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp2
  have val3 : t3.regs.get? .x12 = some c.output := by
    rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),store_other _ _ _ _ _ _ _ (by decide) (by decide),advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.outputPtr
  let t4 := storeAdvanced p c.base 3 t3 (c.slot 16) c.output
  obtain ⟨h3,l4⟩ := l3.store (j := 4) (word := c.output) (ptr := c.frameBase) (a := c.slot 16) e
    (.Regidx 12) (.Regidx 2) 16 rfl (.inl (slot16 c)) (stackAligned e 16 (by decide)) rfl
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp3))
    (reg12 _ _ (by rw [prepare_read (by decide)]; exact val3)) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.slot 16,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x2).map (fun x => (x + 16#64,8))) = _
    rw [sp3]; rfl
  have sp4 : t4.regs.get? .x2 = some c.frameBase :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp3

  obtain ⟨h4,stable⟩ := transfer e l4
  have edge4 : Recorded c (event c.base 4) t4 (enterLeaf c.base t4) := h4.recorded rfl
  refine ⟨enterLeaf c.base t4,edge0 (edge1 (edge2 (edge3 (edge4 (.done _))))),stable,rfl,
    read_put _ _ _,?_,?_,?_,?_,?_⟩
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),store_other _ _ _ _ _ _ _ (by decide) (by decide),store_other _ _ _ _ _ _ _ (by decide) (by decide),store_other _ _ _ _ _ _ _ (by decide) (by decide),advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.statePtr
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),store_other _ _ _ _ _ _ _ (by decide) (by decide),store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact val2
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact val3
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide)]
    exact sp4

  · rw [enterLeaf,read_put_other _ _ _ _ (by decide),read_put,linkAddress]

end Libp2p.McFind.RISCV64
