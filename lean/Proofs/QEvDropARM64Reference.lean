import Proofs.QEvDropARM64Return
import Requirements.QEvDropARM64Equal

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_outside)
open Copy.ARM64 (byteView)

private theorem countAddress_nat {s : State} (extent : (stateAddress s).toNat + (partOffset + capacity) < 2^64) :
    (countAddress s).toNat = (stateAddress s).toNat + 16 := by
  have total : (stateAddress s).toNat + 16 < 2^64 := by
    unfold partOffset capacity at extent
    omega
  rw [countAddress, BitVec.toNat_add, Nat.mod_eq_of_lt]
  · rfl
  · exact total

theorem addresses_nat {base s records accepted}
    (e : Entry base s records accepted) :
    (sourceAddress s records accepted).toNat = (stateAddress s).toNat + (partOffset + removed records accepted) ∧
      (partAddress s).toNat = (stateAddress s).toNat + partOffset := by
  have extent := e.stateExtent
  have bound := e.valid.1
  have counts := count_conservation records accepted
  have total : (stateAddress s).toNat + (partOffset + removed records accepted) < 2^64 := by omega
  have part : (stateAddress s).toNat + partOffset < 2^64 := by omega
  have removedSmall : removed records accepted < 2^64 := by omega
  have second : (partAddress s).toNat = (stateAddress s).toNat + partOffset := by
    rw [partAddress, BitVec.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · exact part
  refine ⟨?_, second⟩
  rw [sourceAddress, BitVec.toNat_add, second, BitVec.toNat_ofNat, Nat.mod_eq_of_lt removedSmall,
    Nat.add_assoc, Nat.mod_eq_of_lt total]

private theorem prepared_cell {s : State} {records : Events} {accepted : Nat} {a : Addr}
    (outside : ¬Span (frame s) 80 a) :
    (preparedMemory s records accepted).cells a = (updatedCount s records accepted).cells a := by
  let job := wordJob records accepted
  have keep (m : Memory) (slotIndex : Nat) (fits : slotIndex + 8 ≤ 80) (v : Addr) :
      (m.write64 (slot s slotIndex) v).cells a = m.cells a :=
    write64_outside m _ v a (fun inside => outside (subspan fits inside))
  change let m := updatedCount s records accepted
         let m := (m.write64 (slot s 16) job.mode).write64 (slot s 24) job.sourceExtent
         let m := (m.write64 (slot s 32) job.stateExtent).write64 (slot s 40) job.sourceOffset
         ((m.write64 (slot s 48) job.destinationOffset).write64 (slot s 56) job.count).cells a = _
  dsimp only
  simp only [keep _ 56 (by decide), keep _ 48 (by decide), keep _ 40 (by decide),
    keep _ 32 (by decide), keep _ 24 (by decide), keep _ 16 (by decide)]

private theorem count_as_bytes {s : State} {records : Events} {accepted address : Nat}
    (extent : (stateAddress s).toNat + (partOffset + capacity) < 2^64)
    (valid : accepts records) (small : address < 2^64)
    (outside : ¬Span (frame s) 80 (BitVec.ofNat 64 address)) :
    byteView (preparedMemory s records accepted) address =
      writeCount (byteView s.mem) (stateAddress s).toNat (retainedCount records accepted) address := by
  have count := countAddress_nat extent
  have fits : retainedCount records accepted < 2^64 := by
    have bound := valid.1
    have sums := count_conservation records accepted
    unfold retainedCount
    unfold capacity at bound
    omega
  have writeRecall := prepared_cell (records := records) (accepted := accepted) outside
  unfold byteView
  rw [show (preparedMemory s records accepted).read8 (BitVec.ofNat 64 address) =
      (updatedCount s records accepted).read8 (BitVec.ofNat 64 address) by
    simp only [Memory.read8, writeRecall]]
  unfold writeCount
  by_cases inside : (stateAddress s).toNat + 16 ≤ address ∧ address < (stateAddress s).toNat + 24
  · rw [if_pos inside]
    let index := address - ((stateAddress s).toNat + 16)
    have indexFit : index < 8 := by dsimp [index]; omega
    have atByte : BitVec.ofNat 64 address = countAddress s + BitVec.ofNat 64 index := by
      have sum : (countAddress s).toNat + index = address := by rw [count]; dsimp [index]; omega
      calc
        _ = BitVec.ofNat 64 ((countAddress s).toNat + index) := congrArg (BitVec.ofNat 64) sum.symm
        _ = _ := by simp [BitVec.ofNat_add]
    rw [atByte, ← Copy.ARM64.byteOfWord _ _ ⟨index, indexFit⟩]
    unfold updatedCount
    rw [VarintLength.ARM64.read64_after_write64]
    apply UInt8.toNat.inj
    simp [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, index]
  · rw [if_neg inside]
    have countApart : ¬Span (countAddress s) 8 (BitVec.ofNat 64 address) := by
      rintro ⟨i, bound, eq⟩
      have countFit : (countAddress s).toNat + i < 2^64 := by
        rw [count]
        unfold partOffset capacity at extent
        omega
      have iFit : i < 2^64 := by omega
      have natEq := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFit, Nat.mod_eq_of_lt small,
        count] at natEq
      exact inside ⟨by omega, by omega⟩
    have saved0 : ¬Span (slot s 0) 8 (BitVec.ofNat 64 address) := fun h => outside (subspan (by decide) h)
    have saved8 : ¬Span (slot s 8) 8 (BitVec.ofNat 64 address) := fun h => outside (subspan (by decide) h)
    simp only [updatedCount, savedMemory, Memory.read8, write64_outside _ _ _ _ countApart,
      write64_outside _ _ _ _ saved8, write64_outside _ _ _ _ saved0]

theorem serial_reference {base s records accepted} (e : Entry base s records accepted) :
    ∃ t, Run base s records accepted t ∧ referenceMatch s t records accepted := by
  obtain ⟨t, run, _, _, _, status, shadow, _⟩ := full_serial e
  refine ⟨t, run, status, ?_⟩
  intro a small outside
  obtain ⟨src, dst⟩ := addresses_nat e
  rw [shadow a small, src, dst]
  have expected := congrArg (fun pair : Nat × Copy.Memory => pair.2 a)
    (copy_effect (byteView s.mem) records accepted 0 (stateAddress s).toNat e.valid)
  unfold Copy.runJob at expected
  rw [resolve_copy records accepted _ _ e.valid] at expected
  change Copy.reference (writeCount (byteView s.mem) (stateAddress s).toNat
    (retainedCount records accepted)) ((stateAddress s).toNat + (partOffset + removed records accepted))
      ((stateAddress s).toNat + partOffset) (retainedCount records accepted) a =
        resultMemory (byteView s.mem) (stateAddress s).toNat records accepted a at expected
  rw [← expected]
  unfold Copy.reference
  split <;> rename_i inside
  · let x := (stateAddress s).toNat + (partOffset + removed records accepted) +
        (a - ((stateAddress s).toNat + partOffset))
    have valid := e.valid.1
    have extent := e.stateExtent
    have sums := count_conservation records accepted
    have xsmall : x < 2^64 := by
      obtain ⟨lo, hi⟩ := inside
      unfold retainedCount at hi
      dsimp [x]
      omega
    have apart : ¬Span (frame s) 80 (BitVec.ofNat 64 x) := by
      intro stack
      have within : Copy.Within (stateAddress s).toNat (partOffset + capacity) x := by
        obtain ⟨lo, hi⟩ := inside
        unfold retainedCount at hi
        dsimp [x]
        exact ⟨by omega, by omega⟩
      exact e.stateFrame _ (natMember within) stack
    exact count_as_bytes e.stateExtent e.valid xsmall apart
  · exact count_as_bytes e.stateExtent e.valid small outside

end Libp2p.QEvDrop.ARM64
