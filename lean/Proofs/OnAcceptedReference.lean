import Requirements.OnAccepted
import Proofs.ConnNewReference
import Proofs.HandleReference

namespace Libp2p.OnAccepted

variable {q : Request}

theorem actionBounds (v : Valid q) : 24 + q.count ≤ q.size ∧ q.size < 2^64 ∧ q.count % 8 = 0 := by
  have h := v.list
  unfold action at h
  split at h <;> exact ⟨h.within,h.sizeFits,h.whole⟩

theorem available (v : Valid q) : word q.size - (word q.count + 24) = word (room q) := by
  obtain ⟨h,_,_⟩ := actionBounds v
  unfold room word
  rw [BitVec.sub_eq_iff_eq_add]
  change word q.size = word (q.size - (24 + q.count)) + (word q.count + word 24)
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add,Nat.add_comm q.count 24,Nat.sub_add_cancel h]

theorem roomNat (v : Valid q) : (word (room q)).toNat = room q := by
  have size := (actionBounds v).2.1
  exact Nat.mod_eq_of_lt (by unfold room; omega)

theorem fits (q : Request) : ShellEvent.Fits (action q) ↔
    if offset q = 0 then 24 ≤ room q else 32 ≤ room q := by
  by_cases h : offset q = 0 <;> simp only [action,h,↓reduceIte] <;> rfl

theorem rowBounds (v : Valid q) (someRow : offset q ≠ 0) :
    2008 ≤ (offset q).toNat ∧ (offset q).toNat + 1680 ≤ q.allocation.heap.start := by
  apply ConnNew.range v.allocation
  have h := (ConnNew.outcome v.allocation).2.2.2.2 someRow
  rw [offset,h]
  exact ConnNew.inside (by rwa [offset,h] at someRow)

theorem enterSecurity (q : Request) : header q + 0x200000000 = security q := by
  have phase := congrArg BitVec.toNat (ConnNew.phase q.allocation)
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at phase
  unfold security header
  rw [← BitVec.append_zero_add_zero_append]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add]
  have lo (x : BitVec 32) : (0#32 ++ x).toNat = x.toNat := by
    rw [BitVec.toNat_append]
    simp
  rw [lo,BitVec.toNat_setWidth]
  change (ConnNew.header q.allocation).toNat / 2^32 = 1 at phase
  change ((ConnNew.header q.allocation).toNat + 8589934592) % 2^64 =
    (12884901888 + (ConnNew.header q.allocation).toNat % 2^32) % 2^64
  omega

theorem encode (v : Valid q) (someRow : offset q ≠ 0) :
    Handle.machineValue ((offset q - word (start q)) * 0x1b1fb1fb2) (header q) = handle q := by
  have h := (ConnNew.outcome v.allocation).2.2.2.2 someRow
  have slot : ConnNew.slot q.allocation ≠ 0 := by rwa [offset,h] at someRow
  obtain ⟨i,hi,loc⟩ := ConnNew.inside slot
  have va := v.allocation
  have fit := va.storage
  unfold AllocSlot.extent at fit
  rw [ConnNew.stride va] at fit
  let table : Slot.Table := ⟨.connection,start q,q.allocation.table.heads.length⟩
  have ext := va.heap.extent
  unfold HeapAlloc.Request.extent at ext
  have ok : Slot.ValidTable q.allocation.heap.start table :=
    ⟨va.start,va.table.2.1,fit,by omega⟩
  have small := va.table.2.2.2.1
  unfold AllocSlot.capacity at small
  let pick : Handle.Selection q.allocation.heap.start := ⟨table,i,ok,hi,by omega⟩
  have selected : offset q = word (start q + i * 1680) := by
    rw [offset,h,loc,AllocSlot.atIndex,ConnNew.stride va]
    rfl
  have inside := Nat.mul_le_mul_right 1680 (Nat.le_of_lt hi)
  have idx : index q = i := by
    unfold index
    rw [selected,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold start; omega),
      Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (by decide)]
  rw [handle,idx,selected]
  exact (Handle.machine_reference pick (header q)).trans (Handle.expected_index pick _)

theorem shifted (x : Word) : (x <<< 27) >>> 32 = (x.extractLsb' 5 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < 32
  · simp [hi,h,show ¬32+i < 27 by omega,show 32+i < 64 by omega,show 32+i-27 = 5+i by omega]
  · simp [h, show ¬32+i < 64 by omega]

end Libp2p.OnAccepted
