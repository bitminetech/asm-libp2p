import Proofs.ZeroARM64Finish
import Proofs.CopyARM64Memory

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.Copy.ARM64 (byteOfWord)
open Libp2p.VarintLength.ARM64 (read64_after_write64 write64_outside)

def Shadow (m : Arm64.Memory) (plain : Zero.Memory) : Prop :=
  ∀ a, a < 2^64 → UInt8.ofNat (m.read8 (BitVec.ofNat 64 a)).toNat = plain a

private theorem readZeroWord (m : Arm64.Memory) (p : Address) (i : Fin 8) :
    (m.write64 p 0).read8 (p + BitVec.ofNat 64 i.val) = 0#8 := by
  rw [← byteOfWord, read64_after_write64]
  exact BitVec.extractLsb'_zero

theorem store_shadow (wide : Bool) {m : Arm64.Memory} {plain : Zero.Memory} {dst : Nat}
    (before : Shadow m plain) (fits : dst + width wide ≤ 2^64) :
    Shadow (storeZero wide m (BitVec.ofNat 64 dst)) (overwrite plain dst (width wide)) := by
  intro a bound
  by_cases inside : dst ≤ a ∧ a < dst + width wide
  · rw [overwrite, if_pos inside]
    have atByte : a = dst + (a - dst) := by omega
    cases wide
    · have eq : a = dst := by simp [width] at inside; omega
      subst a
      simp [storeZero, Memory.read8, Memory.write8]
    · have small : a - dst < 8 := by simp [width] at inside; omega
      simp only [storeZero, if_true]
      rw [show BitVec.ofNat 64 a = BitVec.ofNat 64 dst + BitVec.ofNat 64 (a - dst) by
        rw [← BitVec.ofNat_add, ← atByte]]
      rw [readZeroWord m _ ⟨a - dst, small⟩]
      rfl
  · rw [overwrite, if_neg inside, ← before a bound]
    have apart : ∀ i < width wide, BitVec.ofNat 64 a ≠
        BitVec.ofNat 64 dst + BitVec.ofNat 64 i := by
      intro i hi eq
      rw [← BitVec.ofNat_add] at eq
      have same := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
        Nat.mod_eq_of_lt (by omega : dst + i < 2^64)] at same
      apply inside
      omega
    cases wide
    · have ne := apart 0 (by decide)
      simp only [BitVec.add_zero] at ne
      simp [storeZero, Memory.read8, Memory.write8, ne]
    · have ne := write64_outside m (BitVec.ofNat 64 dst) (BitVec.ofNat 64 a) 0#64
          (fun i => apart i.val i.isLt)
      simp [storeZero, Memory.read8, ne]

theorem stores_shadow (wide : Bool) (n : Nat) {m : Arm64.Memory} {plain : Zero.Memory}
    {dst : Nat} (before : Shadow m plain) (fits : dst + width wide * n ≤ 2^64) :
    Shadow (storeMany wide n m (BitVec.ofNat 64 dst)) (stores plain (width wide) n dst) := by
  induction n generalizing m plain dst with
  | zero => exact before
  | succ n ih =>
    rw [Nat.mul_succ] at fits
    rw [storeMany, stores, ← BitVec.ofNat_add]
    exact ih (store_shadow wide before (by omega)) (by omega)

theorem alignmentMask (x : BitVec 64) : (x &&& 7#64) = 0#64 ↔ x.toNat % 8 = 0 := by
  constructor
  · intro h
    have bits := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_and, show (7#64).toNat = 2^3 - 1 by rfl, show (0#64).toNat = 0 by rfl, Nat.and_two_pow_sub_one_eq_mod (n := 3)] using bits
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa only [BitVec.toNat_and, show (7#64).toNat = 2^3 - 1 by rfl, show (0#64).toNat = 0 by rfl, Nat.and_two_pow_sub_one_eq_mod (n := 3)] using h

theorem output_shadow {s : State} {plain : Zero.Memory} (before : Shadow s.mem plain)
    (extent : (s.readReg64 .x1).toNat + (descriptor s).extent.toNat ≤ 2^64) :
    Shadow (outputMemory s) (reference plain (s.readReg64 .x1).toNat (descriptor s).toJob).2 := by
  let j := descriptor s
  let state := (s.readReg64 .x1).toNat
  let start := state + j.offset.toNat
  let n := wordCount j.toJob
  change state + j.extent.toNat ≤ 2^64 at extent
  change Shadow (outputMemory s) (reference plain state j.toJob).2
  by_cases good : valid j = true
  · have fits := (valid_iff j).mp good
    have range := success_range fits
    change j.offset.toNat + j.count.toNat ≤ j.extent.toNat at range
    have count := wordCount_bound j.toJob
    change 8 * n ≤ j.count.toNat at count
    have room : start + j.count.toNat ≤ 2^64 := by dsimp only [start]; omega
    have word : start + width true * n ≤ 2^64 := by
      change start + 8 * n ≤ 2^64
      omega
    have bytes : start + 8 * n + width false * (j.count.toNat - 8 * n) ≤ 2^64 := by
      change start + 8 * n + 1 * (j.count.toNat - 8 * n) ≤ 2^64
      omega
    have w := stores_shadow true n before word
    have both := stores_shadow false (j.count.toNat - 8 * n) w bytes
    change Shadow
      (storeMany false (j.count.toNat - 8 * n) (storeMany true n s.mem (BitVec.ofNat 64 start))
        (BitVec.ofNat 64 (start + 8 * n)))
      (stores (stores plain 8 n start) 1 (j.toJob.count - 8 * n) (start + 8 * n)) at both
    rw [mixed_stores] at both
    have startWord : BitVec.ofNat 64 start = s.readReg64 .x1 + j.offset := by
      dsimp only [start, state]
      simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.ofNat_add start, startWord] at both
    unfold reference
    rw [if_pos (show j.toJob.offset ≤ j.toJob.extent ∧
      j.toJob.count ≤ j.toJob.extent - j.toJob.offset from fits)]
    have select : (if j.offset &&& 7#64 = 0#64 then j.count.toNat / 8 else 0) = n := by
      simp [n, wordCount, WordJob.toJob, alignmentMask]
    simpa only [outputMemory, show descriptor s = j by rfl, good, if_true, select] using both
  · have bad : ¬ Fits j.toJob := fun fits => good ((valid_iff j).mpr fits)
    have reject : ¬ (j.toJob.offset ≤ j.toJob.extent ∧
      j.toJob.count ≤ j.toJob.extent - j.toJob.offset) := bad
    simpa only [outputMemory, show descriptor s = j by rfl, good, if_false, reference,
      reject] using before

theorem call_reference {base : Address} {s : State} {plain : Zero.Memory}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 0) (job : readable s)
    (state : valid (descriptor s) = true → writable base s)
    (before : Shadow s.mem plain)
    (extent : (s.readReg64 .x1).toNat + (descriptor s).extent.toNat ≤ 2^64)
    (outside : ∀ i : Site, s.readReg64 .lr ≠ pcAt base i) :
    let expected := reference plain (s.readReg64 .x1).toNat (descriptor s).toJob
    ∃ t, Run base (callTrace (descriptor s)) s t ∧
      StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t ∧
      t.pc = s.readReg64 .lr ∧ t.status = s.status ∧
      Shadow t.mem expected.2 ∧ (t.readReg64 .x0).toNat = expected.1 := by
  obtain ⟨t, run, pc, memory, status, value⟩ := call image live entry job state
  refine ⟨t, run, run.first_return outside, pc, status, memory ▸ output_shadow before extent, ?_⟩
  let j := descriptor s
  change t.readReg64 .x0 = (if valid j then 0#64 else 1#64) at value
  change (t.readReg64 .x0).toNat = (reference plain (s.readReg64 .x1).toNat j.toJob).1
  rw [value]
  by_cases good : valid j = true
  · have fits : j.toJob.offset ≤ j.toJob.extent ∧
        j.toJob.count ≤ j.toJob.extent - j.toJob.offset := (valid_iff j).mp good
    simp [reference, fits, good]
  · have reject : ¬(j.toJob.offset ≤ j.toJob.extent ∧
        j.toJob.count ≤ j.toJob.extent - j.toJob.offset) :=
      fun fits => good ((valid_iff j).mpr fits)
    simp [reference, reject, good]

end Libp2p.Zero.ARM64
