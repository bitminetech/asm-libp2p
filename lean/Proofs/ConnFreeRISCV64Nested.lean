import Proofs.ConnFreeRISCV64Transfer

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
  · exact ⟨rfl,.inr (.inr (.inl h))⟩
  exact ⟨rfl,.inr (.inr (.inr h))⟩

theorem slotRegion (e : Boundary c p s) {a : Address}
    (h : c.leaf.arg.Contains a) : c.localMem.Contains a := by
  change c.slot.toNat ≤ a.toNat ∧ a.toNat < c.slot.toNat+8 at h
  change c.frame.toNat ≤ a.toNat ∧ a.toNat < c.frame.toNat+16
  have val : c.frame.toNat+16 ≤ 2^64 := e.frameValid
  unfold Call.slot at h
  bv_omega

theorem leafSeparate (e : Boundary c p s) {a : Address} (h : c.leaf.owned a)
    {x : Address} (prot : c.leaf.protected x) : p.physical x ≠ p.physical a := by
  rcases prot with text|arg|⟨i,hi,rfl⟩
  · exact e.apart _ (.inl h) _ (.inr (.inl text))
  · intro eq
    have hx := slotRegion e arg
    have same := e.injective _ _ (.inr hx) (.inl h) eq
    exact e.disjoint _ h (same ▸ hx)
  · apply e.apart _ (.inl h)
    left
    change c.text.Contains (address (address c.base 52) i)
    unfold address word HeapFree.word
    rw [address_offset]
    exact region_contains_offset _ e.textValid _ (show 52 + i < 64 by omega)

theorem boundary (e : Boundary c p s) (a : Staged c p s t) :
    HeapFree.RISCV64.Boundary c.leaf p t := by
  have span : c.frame.toNat + 16 ≤ 2^64 := e.frameValid
  have align := e.stackAligned
  refine ⟨a.pc,a.state,a.arg,a.sp,a.ra,e.valid.heap,e.leafValid,e.heapValid,?_,?_,e.leafEven,
    e.resumeEven,e.resumeOutside,e.stateAligned,slot_aligned e,?_,?_,e.resume,
    fun _ h => e.profile _ (a.stable.callee h),fun _ h => e.fetchLeaf _ (a.stable.callee h),
    fun _ h x n g => e.read _ (a.stable.callee h) x n (leafRead g),
    fun _ h x n g => e.readUnmasked _ (a.stable.callee h) x n (leafRead g),
    fun _ h => e.dataProfile _ (a.stable.callee h),
    fun _ h x g => e.write _ (a.stable.callee h) x (.inr (.inr g)),
    fun x g => e.contiguous x (.inr (.inr g)),fun x g => e.ordinary x (.inl g),
    fun x y hx hy => e.injective x y (.inl hx) (.inl hy),fun _ h _ => leafSeparate e h⟩
  · change (c.frame+8).toNat+8 ≤ 2^64
    bv_omega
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

theorem savedLink (e : Boundary c p s) : loadWord p (saved c p s) c.frame = c.caller := by
  have first : loadWord p (spills c p s) c.frame = c.caller := by
    unfold loadWord spills storeWord
    exact mapped_saved_word p s c.frame c.caller (e.contiguous _ (.inl rfl))
  refine Eq.trans ?_ first
  unfold loadWord
  apply mapped_equal
  intro i hi
  have bytex := frameByte e hi
  have slotAway (j : Nat) (hj : j < 8) :
      p.physical (address c.frame i) ≠ p.physical c.slot + word j := by
    intro eq
    have same := e.injective _ _ (.inr bytex) (.inr (slotByte e hj))
      (eq.trans (e.contiguous _ (.inr (.inl rfl)) _ hj).symm)
    unfold Call.slot address word HeapFree.word at same
    bv_omega
  have dataAway (j : Nat) (hj : j < 8) :
      p.physical (address c.frame i) ≠ p.physical (c.record+128) + word j := by
    intro eq
    have atByte : c.heap.Contains (address (c.record+128) j) := by
      rw [Call.record,←dataAddr]
      exact heapByte e (dataSlot e.valid) hj
    have same := e.injective _ _ (.inr bytex) (.inl atByte)
      (eq.trans (e.contiguous _ (dataOK e) _ hj).symm)
    exact e.disjoint _ atByte (same ▸ bytex)
  have flagAway (j : Nat) (hj : j < 4) :
      p.physical (address c.frame i) ≠ p.physical (c.record+4) + word j := by
    intro eq
    have atByte : c.heap.Contains (address (c.record+4) j) := by
      change c.heap.Contains (address (address (address c.state c.q.slot) 4) j)
      unfold address word HeapFree.word
      rw [address_offset,address_offset]
      have := e.valid.limit
      exact region_contains_offset _ e.heapValid _
        (show c.q.slot+(4+j) < c.q.heap.extent by unfold HeapFree.Request.extent; omega)
    have same := e.injective _ _ (.inr bytex) (.inl atByte) (eq.trans (e.flagContiguous _ hj).symm)
    exact e.disjoint _ atByte (same ▸ bytex)
  have countAway (j : Nat) (hj : j < 8) :
      p.physical (address c.frame i) ≠ p.physical (c.state+1584) + word j := by
    intro eq
    have atByte := heapByte e (countSlot e.valid) hj
    have same := e.injective _ _ (.inr bytex) (.inl atByte)
      (eq.trans (e.contiguous _ (countOK e) _ hj).symm)
    exact e.disjoint _ atByte (same ▸ bytex)
  change ((saved c p s).mem[(p.physical (address c.frame i)).toNat]?).getD 0 =
    ((spills c p s).mem[(p.physical (address c.frame i)).toNat]?).getD 0
  unfold saved debit clear zero32 storeWord
  rw [← show c.record = record c.state c.q from rfl,ShellPollSet.RISCV64.patchWord_outside _ _ _ _ slotAway,
    ShellPollSet.RISCV64.patchWord_outside _ _ _ _ countAway,
    MuxRst.RISCV64.patchU32_outside _ _ _ _ flagAway,ShellPollSet.RISCV64.patchWord_outside _ _ _ _ dataAway]

end Libp2p.ConnFree.RISCV64
