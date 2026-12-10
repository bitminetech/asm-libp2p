import Proofs.YamuxHeaderARM64Reference

namespace Libp2p.YamuxHeader.ARM64

open Arm64

/-- A store outside the 56-byte code image leaves it available for fetch.
Adapted from asm-discv5@9ae6457308711f096d360a57705fbfb555f45f87. -/
theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 56 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, execute, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have apart' (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 14 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, apart' j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have execSame : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have wordSame : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, execSame.trans execute, wordSame.trans word⟩

/-- A contiguous write preserves memory cells outside its byte addresses.
Adapted from asm-discv5@9ae6457308711f096d360a57705fbfb555f45f87. -/
theorem writeBytes_outside (m : Memory) (p a : BitVec 64) (bytes : List (BitVec 8))
    (outside : ∀ i, i < bytes.length → a ≠ p + BitVec.ofNat 64 i) :
    (m.writeBytes p bytes).cells a = m.cells a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih =>
    have head : a ≠ p := by simpa using outside 0 (by simp)
    have tail (i : Nat) (valid : i < rest.length) : a ≠ p + 1 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact outside (1 + i) (by simp; omega)
    rw [Memory.writeBytes, ih (m.write8 p b) (p + 1#64) tail]
    simp [Memory.write8, head]

theorem outputMemory_outside (s : State) (a : BitVec 64)
    (outside : ∀ i, i < 12 → a ≠ s.readReg64 .x4 + BitVec.ofNat 64 i) :
    (outputMemory s).cells a = s.mem.cells a := by
  rw [outputMemory_eq]
  apply writeBytes_outside
  simpa [expectedBytes] using outside

end Libp2p.YamuxHeader.ARM64
