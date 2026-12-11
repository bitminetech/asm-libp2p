import Proofs.ZeroX86_64Call
import Proofs.ZeroARM64Reference
import Proofs.CopyX86_64Shadow

namespace Libp2p.Zero.X86_64

open X86

def Shadow (m : Mem) (plain : Zero.Memory) : Prop :=
  ∀ a, a < 2^64 → UInt8.ofBitVec (m.read (BitVec.ofNat 64 a)) = plain a

private theorem read_written_byte (m : Mem) (base value : Val) (n i : Nat)
    (hi : i < n) (small : n ≤ 8) :
    (m.writeN base value n).read (base + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  induction n generalizing m base value i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero]
      unfold Mem.writeN
      rw [Libp2p.VarintPut.X86_64.writeN_frame, Mem.read_write_same]
      intro j hj same
      have bad : 0#64 = BitVec.ofNat 64 (1 + j) := by
        have shifted : base = base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]
          exact same
        rw [← BitVec.ofNat_add] at shifted
        exact (BitVec.add_right_inj base).mp (by simpa only [BitVec.add_zero] using shifted)
      have natEq := congrArg BitVec.toNat bad
      change 0 = (1 + j) % 2 ^ 64 at natEq
      rw [Nat.mod_eq_of_lt (show 1 + j < 2 ^ 64 by omega)] at natEq
      omega
    | succ i =>
      have addr : base + BitVec.ofNat 64 (i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        ac_rfl
      unfold Mem.writeN
      rw [addr, ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega
theorem store_shadow (wide : Bool) {m : Mem} {plain : Zero.Memory} {dst : Nat}
    (before : Shadow m plain) (fits : dst + width wide ≤ 2^64) :
    Shadow (storeZero wide m (BitVec.ofNat 64 dst)) (overwrite plain dst (width wide)) := by
  intro a bound
  by_cases inside : dst ≤ a ∧ a < dst + width wide
  · rw [overwrite, if_pos inside]
    have atByte : a = dst + (a - dst) := by omega
    cases wide
    · have eq : a = dst := by simp [width] at inside; omega
      subst a
      rw [show storeZero false m (BitVec.ofNat 64 dst) = m.write (BitVec.ofNat 64 dst) 0#8 from rfl,
        Mem.read_write_same]
      rfl
    · have small : a - dst < 8 := by simp [width] at inside; omega
      change UInt8.ofBitVec ((m.writeN (BitVec.ofNat 64 dst) 0#64 8).read (BitVec.ofNat 64 a)) = 0
      rw [show BitVec.ofNat 64 a = BitVec.ofNat 64 dst + BitVec.ofNat 64 (a - dst) by
        rw [← BitVec.ofNat_add, ← atByte], read_written_byte _ _ _ _ _ small (by decide)]
      simp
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
    rw [passFrame wide m _ _ apart]

theorem stores_shadow (wide : Bool) (n : Nat) {m : Mem} {plain : Zero.Memory}
    {dst : Nat} (before : Shadow m plain) (fits : dst + width wide * n ≤ 2^64) :
    Shadow (storeMany wide n m (BitVec.ofNat 64 dst)) (stores plain (width wide) n dst) := by
  induction n generalizing m plain dst with
  | zero => exact before
  | succ n ih =>
    rw [Nat.mul_succ] at fits
    rw [storeMany, stores, ← BitVec.ofNat_add]
    exact ih (store_shadow wide before (by omega)) (by omega)

theorem output_shadow {s : Cpu} {plain : Zero.Memory} (before : Shadow s.mem plain)
    (extent : s.regs.rsi.toNat + (descriptor s).extent.toNat ≤ 2^64) :
    Shadow (outputMemory s) (reference plain s.regs.rsi.toNat (descriptor s).toJob).2 := by
  let j := descriptor s
  let state := s.regs.rsi.toNat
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
    have bytes : start + 8 * n + width false * (j.count.toNat - n * 8) ≤ 2^64 := by
      change start + 8 * n + 1 * (j.count.toNat - n * 8) ≤ 2^64
      omega
    have w := stores_shadow true n before word
    have both := stores_shadow false (j.count.toNat - n * 8) w bytes
    change Shadow
      (storeMany false (j.count.toNat - n * 8) (storeMany true n s.mem (BitVec.ofNat 64 start))
        (BitVec.ofNat 64 (start + 8 * n)))
      (stores (stores plain 8 n start) 1 (j.toJob.count - n * 8) (start + 8 * n)) at both
    have sameWidth : n * 8 = 8 * n := Nat.mul_comm _ _
    rw [sameWidth, mixed_stores] at both
    have startWord : BitVec.ofNat 64 start = s.regs.rsi + j.offset := by
      dsimp only [start, state]
      simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.ofNat_add start, startWord] at both
    unfold reference
    rw [if_pos (show j.toJob.offset ≤ j.toJob.extent ∧
      j.toJob.count ≤ j.toJob.extent - j.toJob.offset from fits)]
    have select : (if j.offset &&& 7#64 = 0#64 then j.count.toNat / 8 else 0) = n := by
      simp [n, wordCount, WordJob.toJob, ARM64.alignmentMask]
    simpa only [outputMemory, destination, payload, show descriptor s = j by rfl, good, if_true, select, sameWidth] using both
  · have bad : ¬ Fits j.toJob := fun fits => good ((valid_iff j).mpr fits)
    have reject : ¬ (j.toJob.offset ≤ j.toJob.extent ∧
      j.toJob.count ≤ j.toJob.extent - j.toJob.offset) := bad
    simpa only [outputMemory, destination, payload, show descriptor s = j by rfl, good, if_false, reference,
      reject] using before

theorem call_reference {base : Val} {s : Cpu} {plain : Zero.Memory}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (entry : s.rip = sitePC base 0)
    (all : ∀ i, canonical (sitePC base i) = true) (canonicalRet : canonical (returnAddress s) = true)
    (code : valid (descriptor s) = true → Separated base (destination s) (descriptor s).count.toNat)
    (stack : valid (descriptor s) = true → ∀ i < 8, ∀ j < (descriptor s).count.toNat,
      s.regs.rsp + BitVec.ofNat 64 i ≠ destination s + BitVec.ofNat 64 j)
    (before : Shadow s.mem plain) (extent : s.regs.rsi.toNat + (descriptor s).extent.toNat ≤ 2^64)
    (outside : ∀ i : Site, returnAddress s ≠ sitePC base i) :
    let expected := reference plain s.regs.rsi.toNat (descriptor s).toJob
    ∃ t, Run base (callSites (descriptor s)) s t ∧
      dataLog (callSites (descriptor s)) s = callData (descriptor s) s.regs.rdi (destination s) s.regs.rsp ∧
      BeforeReturn base (returnAddress s) (callSites (descriptor s)).length s t ∧
      t.rip = returnAddress s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      Shadow t.mem expected.2 ∧ t.regs.rax.toNat = expected.1 := by
  obtain ⟨t, run, data, pc, memory, live, retStack, value⟩ :=
    call image live entry all canonicalRet code stack
  refine ⟨t, run, data, firstReturn run outside, pc, live, retStack, memory ▸ output_shadow before extent, ?_⟩
  let j := descriptor s
  change t.regs.rax = (if valid j then 0#64 else 1#64) at value
  change t.regs.rax.toNat = (reference plain s.regs.rsi.toNat j.toJob).1
  rw [value]
  by_cases good : valid j = true
  · have fits : j.toJob.offset ≤ j.toJob.extent ∧
        j.toJob.count ≤ j.toJob.extent - j.toJob.offset := (valid_iff j).mp good
    simp [reference, fits, good]
  · have reject : ¬(j.toJob.offset ≤ j.toJob.extent ∧
        j.toJob.count ≤ j.toJob.extent - j.toJob.offset) :=
      fun fits => good ((valid_iff j).mpr fits)
    simp [reference, reject, good]

end Libp2p.Zero.X86_64
