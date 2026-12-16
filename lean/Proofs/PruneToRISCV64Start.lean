import Proofs.PruneToRISCV64Delta
noncomputable section
namespace Libp2p.PruneTo.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem readField (e : Boundary c p s) {a : Address} (ok : c.fields a) :
    loadWord p (spills c p s) a = loadWord p s a := by
  have d0 := Delta.word e (Delta.refl p c.localMem.Contains s) (a:=c.frame) (.inl rfl)
    (fun i hi => region_contains_offset _ e.frameValid i (show i < 112 by omega)) c.caller
  have d1 := Delta.word e d0 (a:=c.frame+8) (.inr (.inl rfl)) (by
    intro i hi
    rw [show address (c.frame+8) i = address c.frame (8 + i) by
      unfold address word; rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl]
    exact region_contains_offset _ e.frameValid _ (show 8 + i < 112 by omega)) c.state
  apply mapped_equal
  intro i hi
  apply Delta.view d1
  intro x hx same
  rcases e.fields _ ok i hi with he|ha
  · exact e.disjoint _ he ((e.injective _ _ (.inr (.inl (.inl he))) (.inl hx) same).symm ▸ hx)
  · exact e.apart _ (.inl hx) _ (.inr (.inl ha)) same

theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c) u ∧ Live c p s u 3 ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧
      u.regs.get? .x11 = some c.input ∧ u.mem = (spills c p s).mem := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-112#12) input
  have adjust : c.stack + (-112#12).signExtend 64 = c.frame := by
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
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl rfl) (e.aligned _ (.inr ⟨rfl,.inl rfl⟩)) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have sp2 : m2.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m2,store_other,sp1]
  have val2 : m2.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m2,m1,store_other,advance_other,e.statePtr]
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+8) c.state
  obtain ⟨h2,l3⟩ := l2.store (j := 3) (word := c.state) (ptr := c.frame) (a := c.frame+8) e
    (.Regidx 10) (.Regidx 2) 8 rfl (.inr (.inl rfl)) (e.aligned _ (.inr ⟨rfl,.inr (.inl rfl)⟩)) rfl
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp2))
    (reg10 _ _ (by rw [prepare_read (by decide)]; exact val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+8,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [sp2]; rfl
  refine ⟨m3,r0 (r1 (r2 (.done _))),l3,?_,?_,?_,rfl⟩
  all_goals simp (disch := decide) only [m3,m2,m1,advance_known,advance_other,store_other,e.inputPtr,e.statePtr]

end Libp2p.PruneTo.RISCV64
