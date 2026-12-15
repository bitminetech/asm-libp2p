import Proofs.StreamResetRISCV64Enter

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
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem Stable.callee (st : Stable p s t) (leaf : HeapFree.RISCV64.Stable p t u) :
    Stable p s u := by
  apply st.trans
  refine ⟨fun r h => leaf.registers r ?_,leaf.tags,leaf.effects,leaf.cycles,leaf.choices,leaf.ordinary⟩
  cases r <;> first | rfl | contradiction

variable {n : Node} {xs : List Node}

theorem region (z : Member c.q n) : (c.child n).heap = c.heap := by
  change (⟨c.state,n.extent⟩ : Region) = _
  rw [z.extent]; rfl

theorem childOwned (z : Member c.q n) {a : Address} (x : (c.child n).owned a) :
    c.heap.Contains a := by
  rw [←region z]
  exact x

theorem childWrite (z : Member c.q n) {a : Address} (h : (c.child n).writable a) : c.writable a := by
  obtain ⟨i,si,rfl⟩ := h
  exact stateWrite (z.slot si)

theorem leafRead (z : Member c.q n) {a : Address} {w : Nat} (h : (c.child n).readable a w) :
    c.readable a w := by
  rcases h with ⟨rfl,h|h⟩
  · exact ⟨rfl,.inr (.inr (.inl h))⟩
  exact ⟨rfl,.inr (childWrite z h)⟩

theorem savedFoot (e : Boundary c p s) (d : ReadyAt c p s t (n::xs)) :
    Footprint c p s (saved c p t n xs) := by
  unfold saved marshal
  exact footprintStep e (footprintStep e d.outside (fieldWrite e 88 rfl (by decide)) (head xs))
    (a:=c.slot) (.inr (.inl rfl)) n.offset

theorem savedInputs (e : Boundary c p s) (d : ReadyAt c p s t (n::xs)) :
    HeapFree.Inputs (loadWord p (saved c p t n xs)) c.state c.slot n := by
  let w := storeWord p t (c.record+88) (head xs)
  exact ⟨written e w (a:=c.slot) (.inr (.inl rfl)) n.offset,
    (laws e).fields (n:=saved c p t n xs) e.valid d.atHead
      (scratch e w (a:=c.slot) (.inr (.inl rfl)) (fun _ h => slotByte e h) n.offset)⟩

theorem slotRegion (e : Boundary c p s) {a : Address}
    (h : c.leaf.arg.Contains a) : c.localMem.Contains a := by
  change c.slot.toNat ≤ a.toNat ∧ a.toNat < c.slot.toNat+8 at h
  change c.frame.toNat ≤ a.toNat ∧ a.toNat < c.frame.toNat+32
  have val : c.frame.toNat+32 ≤ 2^64 := e.frameValid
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
    change c.text.Contains (address (address c.base 60) i)
    unfold address word HeapFree.word
    rw [address_offset]
    exact region_contains_offset _ e.textValid _ (show 60 + i < 112 by omega)

theorem boundary (e : Boundary c p s) (d : ReadyAt c p s t (n::xs)) (a : Staged c p s u)
    (mem : u.mem = (saved c p t n xs).mem) :
    HeapFree.RISCV64.Boundary (c.child n) p u := by
  have z := d.atHead.1 n List.mem_cons_self
  have valid : (c.child n).heap.Valid := by rw [region z]; exact e.heapValid
  have span : c.frame.toNat + 32 ≤ 2^64 := e.frameValid
  have align := e.stackAligned
  refine ⟨a.pc,a.state,a.arg,a.sp,a.ra,z.valid,e.leafValid,valid,?_,?_,e.leafEven,
    e.resumeEven,e.resumeOutside,e.stateAligned,slot_aligned e,?_,?_,e.resume,
    fun _ h => e.profile _ (a.stable.callee h),fun _ h => e.fetchLeaf _ (a.stable.callee h),
    fun _ h x n g => e.read _ (a.stable.callee h) x n (leafRead z g),
    fun _ h x n g => e.readUnmasked _ (a.stable.callee h) x n (leafRead z g),
    fun _ h => e.dataProfile _ (a.stable.callee h),
    fun _ h x g => e.write _ (a.stable.callee h) x (childWrite z g),
    fun x g => e.contiguous x (childWrite z g),fun x g => e.ordinary x (.inl (childOwned z g)),
    fun x y hx hy => e.injective x y (.inl (childOwned z hx)) (.inl (childOwned z hy)),fun _ h _ => leafSeparate e (childOwned z h)⟩
  · change (c.frame+16).toNat+8 ≤ 2^64
    bv_omega
  · intro i hi
    have fit : HeapFree.RISCV64.image.length ≤ HeapFree.RISCV64.executableExtent := by decide +kernel
    have text := region_contains_offset _ e.leafValid i (Nat.lt_of_lt_of_le hi fit)
    have same := savedFoot e d (p.physical (c.leaf.base+word i)) (fun _ h => e.apart _ h _ (.inr (.inl text)))
    change (u.mem[(p.physical (c.leaf.base+word i)).toNat]?).getD 0 = _
    rw [mem,same]
    exact e.callee i hi
  · change (c.stack-32).toNat % 16 = 0
    bv_omega
  · have read := HeapFree.RISCV64.sameRead p mem
    rw [read]
    exact savedInputs e d

end Libp2p.StreamReset.RISCV64
