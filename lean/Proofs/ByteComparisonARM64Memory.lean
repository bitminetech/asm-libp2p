import Proofs.ByteComparisonARM64Mismatch
import Proofs.MplexHeaderARM64

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address)
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (read64_after_write64 read64_write64_disjoint)

theorem frame_aligned (s : State) (aligned : s.sp.toNat % 16 = 0) :
    (frameBase s).toNat % 16 = 0 := by
  rw [frameBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (show 16 ∣ 2^64 by decide)]
  change (s.sp.toNat + 18446744073709551600) % 16 = 0
  omega

theorem frame_pop (s : State) : frameBase s + 16#64 = s.sp := by
  rw [frameBase, BitVec.add_assoc]
  change s.sp + 0#64 = s.sp
  exact BitVec.add_zero _

theorem frame_preserves {s : State} {p : Address} {n : Nat}
    (separate : Disjoint p n (frameBase s) 16) :
    Agree (frameMemory s) s.mem p n := by
  have low : Disjoint p n (frameBase s) 8 := by
    intro a pMember frameMember
    obtain ⟨i, hi, eq⟩ := frameMember
    exact separate a pMember ⟨i, by omega, eq⟩
  have high : Disjoint p n (frameBase s + 8#64) 8 := by
    intro a pMember frameMember
    exact separate a pMember (subspan (offset := 8) (by decide) frameMember)
  have eq : Agree s.mem s.mem p n := fun _ _ => rfl
  exact (eq.write64 low).write64 high

theorem frame_words (s : State) :
    (frameMemory s).read64 (frameBase s) = s.readReg64 .x29 ∧
      (frameMemory s).read64 (frameBase s + 8#64) = s.readReg64 .lr := by
  constructor
  · change ((s.mem.write64 _ _).write64 _ _).read64 _ = _
    rw [read64_write64_disjoint, read64_after_write64]
    intro i j eq
    have disjoint := MplexHeader.partition (base := frameBase s) (left := 8) (right := 8) (by decide)
    apply disjoint (frameBase s + BitVec.ofNat 64 i.val)
    · exact ⟨i.val, i.isLt, rfl⟩
    · exact ⟨j.val, j.isLt, eq⟩
  · exact read64_after_write64 _ _ _

theorem Agree.comparisonImage {base : Address} {m n : Memory}
    (agree : Agree m n base 92) (loaded : ImageLoaded base n) : ImageLoaded base m := by
  intro i
  obtain ⟨aligned, exec, word⟩ := loaded i
  have atSite := agree.subspan (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨aligned, atSite.canExec.trans exec, atSite.read32.trans word⟩

theorem Agree.equalImage {base : Address} {m n : Memory}
    (agree : Agree m n base 144) (loaded : ByteEquality.ARM64.ImageLoaded base n) :
    ByteEquality.ARM64.ImageLoaded base m := by
  intro i
  obtain ⟨aligned, exec, word⟩ := loaded i
  have atSite := agree.subspan (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨aligned, atSite.canExec.trans exec, atSite.read32.trans word⟩

theorem frame_reads {s : State} (p : Address) (size : Nat)
    (grant : s.mem.canRead p size = true) :
    (frameMemory s).canRead p size = true := by
  unfold frameMemory
  apply Libp2p.MplexHeader.ARM64.Memory.write64_canRead
  exact Libp2p.MplexHeader.ARM64.Memory.write64_canRead _ _ _ _ _ grant

theorem restore_words {s t : State}
    (sp : t.sp = frameBase s)
    (saved0 : t.mem.read64 (frameBase s) = s.readReg64 .x29)
    (saved1 : t.mem.read64 (frameBase s + 8#64) = s.readReg64 .lr) :
    returned t =
      (((t.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
        (s.readReg64 .lr)).setPC (s.readReg64 .lr) := by
  simp only [returned, restored, sp, frame_pop, saved0, saved1]

end Libp2p.ByteComparison.ARM64
