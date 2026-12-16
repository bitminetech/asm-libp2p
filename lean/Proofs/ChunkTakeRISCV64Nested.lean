import Proofs.ChunkTakeRISCV64Transfer
import Proofs.ChunkTakeRISCV64State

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
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem Stable.callee (st : Stable p s t) (leaf : HeapFree.RISCV64.Stable p t u) :
    Stable p s u := by
  apply st.trans
  refine ⟨fun r h => leaf.registers r ?_,leaf.tags,leaf.effects,leaf.cycles,leaf.choices,leaf.ordinary⟩
  cases r <;> first | rfl | contradiction

theorem leafRead {a : Address} {n : Nat} (h : c.leaf.readable a n) : c.readable a n := by
  rcases h with ⟨rfl,h|h⟩
  · exact ⟨rfl,.inl h⟩
  exact ⟨rfl,.inr (.inl (.inr (.inr h)))⟩

theorem leafSeparate (e : Boundary c p s) {a : Address} (h : c.leaf.owned a)
    {x : Address} (prot : c.leaf.protected x) : p.physical x ≠ p.physical a := by
  rcases prot with text|arg|⟨i,hi,rfl⟩
  · exact e.apart _ (.inl h) _ (.inr (.inl text))
  · exact e.apart _ (.inl h) _ (.inr (.inr (.inl arg)))
  · apply e.apart _ (.inl h)
    left
    change c.text.Contains (address (address c.base 156) i)
    unfold address word HeapFree.word
    rw [address_offset]
    exact region_contains_offset _ e.textValid _ (show 156 + i < 168 by omega)

theorem boundary (e : Boundary c p s) (a : Staged c p s t) :
    HeapFree.RISCV64.Boundary c.leaf p t := by
  have span : c.frame.toNat + 16 ≤ 2^64 := e.frameValid
  have align := e.stackAligned
  refine ⟨a.pc,a.state,a.arg,a.sp,a.ra,e.valid.heap,e.leafValid,e.heapValid,?_,?_,e.leafEven,
    e.resumeEven,e.resumeOutside,e.stateAligned,e.inputAligned,?_,?_,e.resume,
    fun _ h => e.profile _ (a.stable.callee h),fun _ h => e.fetchLeaf _ (a.stable.callee h),
    fun _ h x n g => e.read _ (a.stable.callee h) x n (leafRead g),
    fun _ h x n g => e.readUnmasked _ (a.stable.callee h) x n (leafRead g),
    fun _ h => e.dataProfile _ (a.stable.callee h),
    fun _ h x g => e.write _ (a.stable.callee h) x (.inr (.inr g)),
    fun x g => e.contiguous x (.inr (.inr g)),fun x g => e.ordinary x (.inl g),
    fun x y hx hy => e.injective x y (.inl hx) (.inl hy),fun _ h _ => leafSeparate e h⟩
  · exact e.argValid
  · intro i hi
    have fit : HeapFree.RISCV64.image.length ≤ HeapFree.RISCV64.executableExtent := by decide +kernel
    have text := region_contains_offset _ e.leafValid i (Nat.lt_of_lt_of_le hi fit)
    have same := outside e (p.physical (c.leaf.base+word i)) (fun _ h => e.apart _ h _ (.inr (.inl text)))
    change (t.mem[(p.physical (c.leaf.base+word i)).toNat]?).getD 0 = _
    rw [a.mem,same]
    exact e.callee i hi
  · change (c.stack-16).toNat % 16 = 0
    bv_omega
  · have read := HeapFree.RISCV64.sameRead p a.mem
    rw [read]
    exact savedInputs e


end Libp2p.ChunkTake.RISCV64
