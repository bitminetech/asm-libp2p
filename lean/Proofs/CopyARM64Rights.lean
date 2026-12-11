import Proofs.CopyARM64ScheduledCall
import Proofs.CopyLayout

namespace Libp2p.Copy.ARM64

open Arm64

private theorem canReadCombine (m : Arm64.Memory) (address : Word) (count : Nat)
    (reads : ∀ i < count, m.canRead (address + BitVec.ofNat 64 i) 1 = true) :
    m.canRead address count = true := by
  induction count generalizing address with
  | zero => rfl
  | succ n ih =>
    have head := reads 0 (Nat.zero_lt_succ n)
    simp only [BitVec.add_zero] at head
    have tail : m.canRead (address + 1) n = true := by
      apply ih
      intro i h
      have shifted : address + 1 + BitVec.ofNat 64 i = address + BitVec.ofNat 64 (i + 1) := by
        change address + BitVec.ofNat 64 1 + BitVec.ofNat 64 i = _
        rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 1), ← BitVec.ofNat_add]
      rw [shifted]
      exact reads (i + 1) (by omega)
    have parts := Bool.and_eq_true_iff.mp tail
    have initial := Bool.and_eq_true_iff.mp head
    have allowed : (m.perm address).r = true := by
      simpa only [Memory.allPerm, Bool.and_true] using initial.1
    have stable : (!m.isLazyFree address) = true := by
      simpa only [Memory.allNoLazyFree, Bool.and_true] using initial.2
    change (((m.perm address).r && m.allPerm (fun p => p.r) (address + 1) n) &&
      ((!m.isLazyFree address) && m.allNoLazyFree (address + 1) n)) = true
    rw [parts.1, parts.2, allowed, stable]
    rfl

private theorem canWriteCombine (m : Arm64.Memory) (address : Word) (count : Nat)
    (writes : ∀ i < count, m.canWrite (address + BitVec.ofNat 64 i) 1 = true) :
    m.canWrite address count = true := by
  induction count generalizing address with
  | zero => rfl
  | succ n ih =>
    have head := writes 0 (Nat.zero_lt_succ n)
    simp only [BitVec.add_zero] at head
    have tail : m.canWrite (address + 1) n = true := by
      apply ih
      intro i h
      have shifted : address + 1 + BitVec.ofNat 64 i = address + BitVec.ofNat 64 (i + 1) := by
        change address + BitVec.ofNat 64 1 + BitVec.ofNat 64 i = _
        rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 1), ← BitVec.ofNat_add]
      rw [shifted]
      exact writes (i + 1) (by omega)
    simp only [Memory.canWrite, Memory.allPerm, Bool.and_true] at head
    change (((m.perm address).w && !(m.perm address).x) && m.canWrite (address + 1) n) = true
    rw [tail, head]
    rfl

/-- These permissions are established for independently borrowed extents before
the descriptor is read. Matching extent words bind the descriptor to those loans. -/
structure BufferRights (base : Word) (s : State) (sourceExtent stateExtent : Nat) : Prop where
  sourceRead : ∀ a, Within (s.readReg64 .x1).toNat sourceExtent a →
    s.mem.canRead (BitVec.ofNat 64 a) 1 = true
  stateRead : ∀ a, Within (s.readReg64 .x2).toNat stateExtent a →
    s.mem.canRead (BitVec.ofNat 64 a) 1 = true
  stateWrite : ∀ a, Within (s.readReg64 .x2).toNat stateExtent a →
    s.mem.canWrite (BitVec.ofNat 64 a) 1 = true
  stateApart : ∀ a, Within (s.readReg64 .x2).toNat stateExtent a →
    Separated base (BitVec.ofNat 64 a) 1
  descriptorApart : ∀ a, Within (s.readReg64 .x2).toNat stateExtent a →
    ¬Within (s.readReg64 .x0).toNat 48 a

theorem payloadRights {base : Word} {s : State} {src dst count : Word} {sourceExtent stateExtent : Nat}
    (layout : Layout (readJob s).toJob (s.readReg64 .x1).toNat (s.readReg64 .x2).toNat)
    (buffers : BufferRights base s sourceExtent stateExtent)
    (sourceMatch : (readJob s).sourceExtent.toNat = sourceExtent)
    (stateMatch : (readJob s).stateExtent.toNat = stateExtent)
    (valid : (wordPlan (readJob s) (s.readReg64 .x1) (s.readReg64 .x2)).2 = some (src, dst, count)) :
    PayloadRights base s.mem src dst count := by
  obtain ⟨r, planned, sr, dest, n⟩ := plan_ranges layout valid
  have fit := resolved_fit layout planned
  obtain ⟨overlap, dstRange, srcRange⟩ := resolved_bounds _ _ _ _ layout planned
  change (readJob s).toJob.sourceExtent = sourceExtent at sourceMatch
  change (readJob s).toJob.stateExtent = stateExtent at stateMatch
  rw [sr, dest, n] at overlap fit
  rw [dest, n, stateMatch] at dstRange
  rw [sr, n, sourceMatch, stateMatch] at srcRange
  have grants (offset width : Nat) (inside : offset + width ≤ count.toNat) :
      s.mem.canRead (src + BitVec.ofNat 64 offset) width = true ∧
      s.mem.canWrite (dst + BitVec.ofNat 64 offset) width = true ∧
      Separated base (dst + BitVec.ofNat 64 offset) width := by
    have shifted (p : Word) (i : Nat) :
        p + BitVec.ofNat 64 offset + BitVec.ofNat 64 i = BitVec.ofNat 64 (p.toNat + (offset + i)) := by
      simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
    refine ⟨canReadCombine _ _ _ ?_, canWriteCombine _ _ _ ?_, ?_⟩
    · intro i hi
      have loc := srcRange (offset + i) (by omega)
      rw [shifted]
      split at loc
      · exact buffers.sourceRead _ loc
      · exact buffers.stateRead _ loc
    · intro i hi
      rw [shifted]
      exact buffers.stateWrite _ (dstRange (offset + i) (by omega))
    · intro site i j hj
      rw [shifted]
      have sep := buffers.stateApart _ (dstRange (offset + j) (by omega)) site i 0 (by decide)
      simpa only [BitVec.add_zero] using sep
  refine ⟨Nat.le_of_lt fit.1, Nat.le_of_lt fit.2, overlap, ?_, ?_⟩
  · intro i hi
    exact grants (8 * i) 8 (by omega)
  · intro i hi
    dsimp only
    rw [← BitVec.ofNat_add]
    exact grants (8 * (count.toNat / 8) + i) 1 (by omega)

end Libp2p.Copy.ARM64
