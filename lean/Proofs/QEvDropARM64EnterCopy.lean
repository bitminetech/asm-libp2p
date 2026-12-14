import Proofs.QEvDropARM64Prepare

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)

private theorem byteValue {base : Addr} {extent address : Nat}
    (inRange : Copy.Within base.toNat extent address) :
    base + BitVec.ofNat 64 (address - base.toNat) = BitVec.ofNat 64 address := by
  have sum : base.toNat + (address - base.toNat) = address := by
    unfold Copy.Within at inRange
    omega
  calc
    _ = BitVec.ofNat 64 base.toNat + BitVec.ofNat 64 (address - base.toNat) := by simp
    _ = _ := by rw [← BitVec.ofNat_add, sum]

theorem natMember {base : Addr} {extent address : Nat}
    (inRange : Copy.Within base.toNat extent address) :
    Span base extent (BitVec.ofNat 64 address) := by
  refine ⟨address - base.toNat, ?_, (byteValue inRange).symm⟩
  unfold Copy.Within at inRange
  omega

private theorem bodyByte {base : Addr} (i : Copy.ARM64.Site) (j : Fin 4) :
    Span base 184 (Copy.ARM64.sitePC base i + BitVec.ofNat 64 j.val) := by
  refine ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega, ?_⟩
  rw [Copy.ARM64.sitePC, BitVec.ofNat_add, BitVec.add_assoc]

theorem enter_copy {base original scanned records accepted}
    (e : Entry base original records accepted) (p : AtPrepare base original scanned records accepted) :
    Copy.ARM64.Entry (callee base) (prepareState base original scanned records accepted 29) 0
      (partOffset + capacity) := by
  let ready := prepareState base original scanned records accepted 29
  obtain ⟨descriptor, zeroSource, state, link, pc, running, sp, memory⟩ := prepared_at_copy p
  have job := prepared_read_job p
  have at16 := stack_slot_nat original 16 (by decide) e.frameExtent
  have at64 := stack_slot_nat original 64 (by decide) e.frameExtent
  have slot16 : (slot original 16).toNat % 8 = 0 := by
    rw [at16]
    have := e.frameExtent
    have := e.stackAligned
    omega
  have slot64 : (slot original 64).toNat % 8 = 0 := by
    rw [at64]
    have := e.frameExtent
    have := e.stackAligned
    omega
  have fit : (slot original 16).toNat + 48 < 2^64 := by
    rw [at16]
    have := e.frameExtent
    have := original.sp.isLt
    omega
  have sourceOutside : ¬Copy.Within (stateAddress original).toNat (partOffset + capacity)
      (slot original 64).toNat := by
    intro inside
    have member := natMember inside
    have member' : Span (stateAddress original) (partOffset + capacity) (slot original 64) := by
      simpa using member
    exact e.stateFrame _ member' ⟨64, by decide, rfl⟩
  have preservedImage : Copy.ARM64.ImageLoaded (callee base) ready.mem := by
    rw [memory]
    intro i
    obtain ⟨aligned, exec, bytes⟩ := e.leaf i
    have atLeaf := (prepare_agree original records accepted 6 (by simp) true e.leafFrame
      (fun a leaf state => e.stateLeaf a state leaf)).subspan
      (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
    exact ⟨aligned, atLeaf.canExec.trans exec, atLeaf.read32.trans bytes⟩
  have reads (address : Addr) (size : Nat) (yes : original.mem.canRead address size = true) :
      ready.mem.canRead address size = true := by
    rw [memory]
    exact (prepare_grants original records accepted 6 true address size).1 yes
  have writes (address : Addr) (size : Nat) (yes : original.mem.canWrite address size = true) :
      ready.mem.canWrite address size = true := by
    rw [memory]
    exact (prepare_grants original records accepted 6 true address size).2.trans yes
  refine ⟨?_, preservedImage, running, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Copy.ARM64.sitePC] using pc
  · simpa [descriptor] using slot16
  · simpa [descriptor] using fit
  · rw [sp]
    have at0 := stack_slot_nat original 0 (by decide) e.frameExtent
    change (frame original + 0#64).toNat = _ at at0
    simp at at0
    rw [at0]
    have := e.frameExtent
    have := e.stackAligned
    omega
  · rw [job, zeroSource, state]
    refine ⟨slot64, e.stateAligned, ?_, ?_, Or.inr (Or.inr rfl)⟩
    · simpa [wordJob, copyJob, Copy.WordJob.toJob] using (slot original 64).isLt
    · simpa [wordJob, copyJob, Copy.WordJob.toJob, partOffset, capacity] using e.stateExtent
  · rw [zeroSource, state]
    intro same
    apply sourceOutside
    rw [same]
    have : 0 < partOffset + capacity := by decide
    exact ⟨Nat.le_refl _, by omega⟩
  · intro _
    simpa [zeroSource, state] using sourceOutside
  · rw [job]
    rfl
  · rw [job]
    rfl
  · intro i
    rw [descriptor]
    have addr : slot original 16 + BitVec.ofNat 64 (8 * i.val) = slot original (16 + 8 * i.val) := by
      rw [slot, slot, BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact reads _ _ (e.readStack _ (by omega) (by have := i.isLt; omega))
  · constructor
    · intro a inside
      unfold Copy.Within at inside
      omega
    · intro a inside
      rw [state] at inside
      have remain : a - (stateAddress original).toNat + 1 ≤ partOffset + capacity := by
        unfold Copy.Within at inside
        omega
      rw [← byteValue inside]
      exact reads _ _ (e.stateReadable _ _ remain)
    · intro a inside
      rw [state] at inside
      have remain : a - (stateAddress original).toNat + 1 ≤ partOffset + capacity := by
        unfold Copy.Within at inside
        omega
      rw [← byteValue inside]
      exact writes _ _ (e.stateWritable _ _ remain)
    · intro a inside i j byte small same
      rw [state] at inside
      have z : byte = 0 := by omega
      subst byte
      have atState := natMember inside
      apply e.stateLeaf (BitVec.ofNat 64 a) atState
      change _ = BitVec.ofNat 64 a + 0#64 at same
      simp only [BitVec.add_zero] at same
      rw [← same]
      exact bodyByte i j
    · intro a inside desc
      rw [state] at inside
      rw [descriptor] at desc
      exact e.stateFrame _ (natMember inside)
        (subspan (offset := 16) (size := 48) (by decide) (natMember desc))
  · intro i same
    apply e.imagesApart (resume base) ⟨116, by decide, rfl⟩
    rw [link] at same
    rw [same]
    exact ⟨4 * i.val, by have := i.isLt; omega, rfl⟩

end Libp2p.QEvDrop.ARM64
