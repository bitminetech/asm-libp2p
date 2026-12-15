import Proofs.OnStreamResetRISCV64Branch
import Proofs.OnStreamResetRISCV64Frame
noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open OnStreamClose (inTable hit route header flags kind visible live matchesGeneration app slot record)
open Slot (low32 high32)

theorem setup (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (entry c) t ∧ Live c p s t 2 ∧
      t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
      t.regs.get? .x11 = some c.input ∧ t.mem = (saved c p s).mem := by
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


  have val2 : t2.regs.get? .x10 = some c.state :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.statePtr)

  exact ⟨t2,edge0 (edge1 (.done _)),l2,sp2,val2,
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.inputPtr),rfl⟩

theorem field (e : Boundary c p s) (inside : inTable c.q.row)
    (d : Nat) (al : d%8 = 0) (cap : d ≤ 32) :
    c.readable (c.record+word d) 8 ∧ (c.record+word d).toNat % 8 = 0 := by
  obtain ⟨_,a,h⟩ := OnStreamClose.slot_bound e.valid.table inside
  unfold Call.record record word StreamReset.word HeapFree.word
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨⟨rfl,.inr (.inr ⟨_,by omega,by omega,rfl⟩)⟩,aligned_offset _ _ e.stateAligned (by omega)⟩

def Ready (c : Call) (p : Mapping) (s t : Machine) :=
  t.regs.get? .x2 = some c.frame ∧ t.mem = (saved c p s).mem ∧
    if found c.q then Live c p s t 25 ∧ t.regs.get? .x10 = some c.state ∧
        t.regs.get? .x15 = some (word (slot c.q.row))
    else Live c p s t 28

end Libp2p.OnStreamReset.RISCV64
