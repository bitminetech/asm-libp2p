import Proofs.MuxRstRISCV64Boundary
import Proofs.ChunkTakeRISCV64Recorded
import Requirements.ChunkTakeRISCV64Equal
import Proofs.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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


theorem frame_aligned (h : c.stack.toNat % 16 = 0) : c.frame.toNat % 8 = 0 := by
  unfold Call.frame; bv_omega

theorem slot_aligned (e : Boundary c p s) : c.slot.toNat % 8 = 0 :=
  aligned_offset _ 8 e.inputAligned (by decide)

theorem alignWrite (e : Boundary c p s) {x : Address} (ok : c.writable x) : x.toNat % 8 = 0 := by
  rcases ok with rfl|rfl|⟨i,si,rfl⟩
  · exact frame_aligned e.stackAligned
  · exact slot_aligned e
  exact aligned_offset _ i e.stateAligned si.1

theorem alignRead (e : Boundary c p s) {x : Address} (ok : c.readable x 8) : x.toNat % 8 = 0 :=
  by
    rcases ok.2 with rfl|w|rfl|rfl
    · exact e.inputAligned
    · exact alignWrite e w
    · exact aligned_offset _ 16 e.inputAligned (by decide)
    · exact aligned_offset _ 24 e.inputAligned (by decide)

theorem heapByte (e : Boundary c p s) {x : Nat} (h : HeapFree.Slot c.q.heap x)
    {j : Nat} (hj : j < 8) : c.heap.Contains (address (c.state+word x) j) := by
  change c.heap.Contains (address (address c.state x) j)
  unfold address word HeapFree.word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show x+j < c.q.heap.extent by have := h.2; omega)

theorem frameByte (e : Boundary c p s) {i : Nat} (h : i < 8) :
    c.localMem.Contains (address c.frame i) :=
  region_contains_offset _ e.frameValid _ (show i < 16 by omega)


theorem slotByte (e : Boundary c p s) {i : Nat} (h : i < 8) :
    c.receipt.Contains (address c.slot i) :=
  region_contains_offset _ e.receiptValid _ h

theorem spilledLink (e : Boundary c p s) : loadWord p (spills c p s) c.frame = c.caller :=
  mapped_saved_word p s c.frame c.caller (e.contiguous _ (.inl rfl))

theorem preserveLink (e : Boundary c p s) {a v : Address}
    (ok : a = c.slot ∨ Cell c.state c.q a) (link : loadWord p t c.frame = c.caller) :
    loadWord p (storeWord p t a v) c.frame = c.caller := by
  refine Eq.trans ?_ link
  apply mapped_equal
  intro i hi
  have f := frameByte e hi
  have ready : c.writable a := .inr ok
  change ((storeWord p t a v).mem[(p.physical (address c.frame i)).toNat]?).getD 0 = _
  unfold storeWord
  rw [ShellPollSet.RISCV64.patchWord_outside]
  · rfl
  intro j hj eq
  have same := e.injective _ _ (.inr (.inl f)) (wordOwned e ready _ hj)
    (eq.trans (e.contiguous _ ready _ hj).symm)
  rcases ok with rfl|⟨n,hn,rfl⟩
  · exact e.distinct _ (.inr f) (same.symm ▸ slotByte e hj)
  exact e.disjoint _ (heapByte e hn hj) (same ▸ f)

end Libp2p.ChunkTake.RISCV64
