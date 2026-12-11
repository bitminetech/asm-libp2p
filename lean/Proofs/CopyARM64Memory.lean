import Proofs.CopyARM64Loop

namespace Libp2p.Copy.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (read64_after_write64 write64_outside)

def byteView (m : Arm64.Memory) : Copy.Memory :=
  fun a => UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 a))

theorem byteOfWord (m : Arm64.Memory) (p : Word) (i : Fin 8) :
    (m.read64 p).extractLsb' (8 * i.val) 8 = m.read8 (p + BitVec.ofNat 64 i.val) := by
  have options : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases options with h | h | h | h | h | h | h | h <;>
    simp only [h, Memory.read64, Nat.mul_zero, BitVec.add_zero]
  all_goals
    repeat' first
      | rw [BitVec.extractLsb'_append_eq_right]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      | rfl
  exact BitVec.extractLsb'_eq_self

private theorem readAfterWord (m : Arm64.Memory) (p src : Word) (i : Fin 8) :
    (m.write64 p (m.read64 src)).read8 (p + BitVec.ofNat 64 i.val) =
      m.read8 (src + BitVec.ofNat 64 i.val) := by
  rw [← byteOfWord, read64_after_write64, byteOfWord]

private theorem readAfterByte (m : Arm64.Memory) (p src : Word) :
    (m.write8 p (m.read8 src)).read8 p = m.read8 src := by
  simp [Memory.read8, Memory.write8]

theorem onePass_byteView (wide : Bool) (m : Arm64.Memory) (src dst a : Nat)
    (srcBound : src + passWidth wide ≤ 2^64) (dstBound : dst + passWidth wide ≤ 2^64)
    (aBound : a < 2^64) :
    byteView (passMemory wide m (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst)) a =
      reference (byteView m) src dst (passWidth wide) a := by
  by_cases inside : Within dst (passWidth wide) a
  · rw [reference, if_pos inside]
    have ha : a = dst + (a - dst) := by unfold Within at inside; omega
    cases wide
    · have eq : a = dst := by simp [Within, passWidth] at inside; omega
      subst a
      simp [byteView, passMemory, readAfterByte]
    · have i : a - dst < 8 := by simp [Within, passWidth] at inside; omega
      simp only [byteView, passMemory, if_true]
      rw [show BitVec.ofNat 64 a = BitVec.ofNat 64 dst + BitVec.ofNat 64 (a - dst) by
        rw [← BitVec.ofNat_add, ← ha]]
      rw [readAfterWord m _ _ ⟨a - dst, i⟩, ← BitVec.ofNat_add]
  · rw [reference, if_neg inside]
    have apart : ∀ i < passWidth wide, BitVec.ofNat 64 a ≠
        BitVec.ofNat 64 dst + BitVec.ofNat 64 i := by
      intro i hi eq
      rw [← BitVec.ofNat_add] at eq
      have same := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt aBound,
        Nat.mod_eq_of_lt (by omega : dst + i < 2^64)] at same
      apply inside
      unfold Within
      omega
    cases wide
    · have ne := apart 0 (by decide)
      simp only [BitVec.add_zero] at ne
      simp [passMemory, byteView, Memory.read8, Memory.write8, ne]
    · have ne := write64_outside m (BitVec.ofNat 64 dst) (BitVec.ofNat 64 a)
          (m.read64 (BitVec.ofNat 64 src)) (fun i => apart i.val i.isLt)
      simp [passMemory, byteView, Memory.read8, ne]

end Libp2p.Copy.ARM64

namespace Libp2p.Copy.ARM64

open Arm64

def Shadow (m : Arm64.Memory) (pure : Copy.Memory) : Prop :=
  ∀ a < 2^64, byteView m a = pure a

theorem pass_shadow (wide : Bool) {m : Arm64.Memory} {pure : Copy.Memory} {src dst : Nat}
    (shadow : Shadow m pure) (sourceBound : src + passWidth wide ≤ 2^64)
    (destBound : dst + passWidth wide ≤ 2^64) :
    Shadow (passMemory wide m (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst))
      (reference pure src dst (passWidth wide)) := by
  intro a bound
  rw [onePass_byteView wide _ _ _ _ sourceBound destBound bound]
  by_cases inside : Within dst (passWidth wide) a
  · simp only [reference, if_pos inside]
    apply shadow
    unfold Within at inside
    omega
  · simp only [reference, if_neg inside]
    exact shadow a bound

theorem passes_shadow (wide : Bool) (n : Nat) (m : Arm64.Memory) (pure : Copy.Memory)
    (src dst index : Nat) (shadow : Shadow m pure)
    (srcRoom : src + index + n * passWidth wide ≤ 2^64)
    (dstRoom : dst + index + n * passWidth wide ≤ 2^64) :
    Shadow (passesMemory wide n m (BitVec.ofNat 64 (src + index)) (BitVec.ofNat 64 (dst + index)))
      (chunkLoop src dst index (passWidth wide) n pure) := by
  induction n generalizing index m pure with
  | zero => exact shadow
  | succ n ih =>
    have sourceFit : src + index + passWidth wide ≤ 2^64 := by
      rw [Nat.succ_mul] at srcRoom
      omega
    have destFit : dst + index + passWidth wide ≤ 2^64 := by
      rw [Nat.succ_mul] at dstRoom
      omega
    simp only [passesMemory, chunkLoop, ← BitVec.ofNat_add, Nat.add_assoc]
    apply ih (shadow := pass_shadow wide shadow sourceFit destFit)
    · rw [Nat.succ_mul] at srcRoom
      omega
    · rw [Nat.succ_mul] at dstRoom
      omega

theorem mixedMemory_exact (m : Arm64.Memory) (src dst count : Nat)
    (sourceFit : src + count ≤ 2^64) (destinationFit : dst + count ≤ 2^64)
    (safe : ForwardSafe src dst count) :
    Shadow (mixedMemory m (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst) count)
      (reference (byteView m) src dst count) := by
  let words := count / 8
  let remainder := count % 8
  let wordBytes := 8 * words
  have wordsFit : wordBytes ≤ count := by dsimp [wordBytes, words]; omega
  have split : wordBytes + remainder = count := by dsimp [wordBytes, words, remainder]; omega
  have initial : Shadow m (byteView m) := fun _ _ => rfl
  have copied := passes_shadow true words m (byteView m) src dst 0 initial
    (by simp [passWidth]; omega) (by simp [passWidth]; omega)
  simp only [Nat.add_zero] at copied
  have done := passes_shadow false remainder _ _ src dst wordBytes copied
    (by simp [passWidth]; omega) (by simp [passWidth]; omega)
  rw [← payloadCopy_exact true (byteView m) src dst count safe]
  have tail : count - 8 * (count / 8) = count % 8 := by omega
  simpa [mixedMemory, BitVec.ofNat_add, wordBytes, words, remainder, passWidth, payloadCopy, wideCount, tail]
    using done

end Libp2p.Copy.ARM64
