import Proofs.ZeroARM64Loop
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (write64_outside write8_perm write8_allPerm)

def Separated (base address : Address) (width : Nat) : Prop :=
  ∀ (site : Site) (byte : Fin 4) (i : Nat), i < width →
    pcAt base site + BitVec.ofNat 64 byte.val ≠ address + BitVec.ofNat 64 i

theorem retainImageWord {base address : Address} {m : Arm64.Memory} (word : Address)
    (loaded : ImageLoaded base m) (separate : Separated base address 8) :
    ImageLoaded base (m.write64 address word) := by
  intro site
  let pc := pcAt base site
  obtain ⟨aligned, executable, known⟩ := loaded site
  change m.canExec pc 4 = true at executable
  change m.read32 pc = words[site.val]! at known
  have cell (j : Fin 4) :=
    write64_outside m address (pc + BitVec.ofNat 64 j.val) word
      (fun i => separate site j i.val i.isLt)
  have h0 : (m.write64 address word).cells (pc + 0#64) = m.cells (pc + 0#64) := cell 0
  have h1 : (m.write64 address word).cells (pc + 1#64) = m.cells (pc + 1#64) := cell 1
  have h2 : (m.write64 address word).cells (pc + 2#64) = m.cells (pc + 2#64) := cell 2
  have h3 : (m.write64 address word).cells (pc + 3#64) = m.cells (pc + 3#64) := cell 3
  simp only [BitVec.add_zero] at h0
  refine ⟨aligned, ?_, ?_⟩
  · change (m.write64 address word).canExec pc 4 = true
    simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3]
      using executable
  · change (m.write64 address word).read32 pc = _
    simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using known

theorem retainImageByte {base address : Address} {m : Arm64.Memory} (byte : BitVec 8)
    (loaded : ImageLoaded base m) (separate : Separated base address 1) :
    ImageLoaded base (m.write8 address byte) := by
  intro site
  let pc := pcAt base site
  obtain ⟨aligned, executable, known⟩ := loaded site
  change m.canExec pc 4 = true at executable
  change m.read32 pc = words[site.val]! at known
  have unchanged (i : Fin 4) : (m.write8 address byte).read8 (pc + BitVec.ofNat 64 i.val) =
      m.read8 (pc + BitVec.ofNat 64 i.val) := by
    have apart : pc + BitVec.ofNat 64 i.val ≠ address := by simpa using separate site i 0 (by decide)
    simp [Memory.write8, Memory.read8, apart]
  refine ⟨aligned, ?_, ?_⟩
  · change (m.write8 address byte).canExec pc 4 = true
    simpa [Memory.canExec, Memory.allPerm, write8_perm, BitVec.add_assoc] using executable
  · change (m.write8 address byte).read32 pc = _
    have h0 : (m.write8 address byte).read8 pc = m.read8 pc := by
      simpa only [show BitVec.ofNat 64 (0 : Fin 4).val = 0#64 from rfl, BitVec.add_zero]
        using unchanged 0
    have h1 : (m.write8 address byte).read8 (pc + 1#64) = m.read8 (pc + 1#64) := unchanged 1
    have h2 : (m.write8 address byte).read8 (pc + 2#64) = m.read8 (pc + 2#64) := unchanged 2
    have h3 : (m.write8 address byte).read8 (pc + 3#64) = m.read8 (pc + 3#64) := unchanged 3
    simp only [Memory.read32, BitVec.add_zero] at known ⊢
    rw [h0, h1, h2, h3]
    exact known

def width (wide : Bool) : Nat := if wide then 8 else 1

def loopSite (wide : Bool) : Site := if wide then 11 else 17

def iteration (wide : Bool) : List Site :=
  if wide then [11, 12, 13, 14, 15, 16] else [17, 18, 19, 20, 21]

def storeZero (wide : Bool) (m : Arm64.Memory) (dst : Address) : Arm64.Memory :=
  if wide then m.write64 dst 0 else m.write8 dst 0

def storeMany (wide : Bool) : Nat → Arm64.Memory → Address → Arm64.Memory
  | 0, m, _ => m
  | n + 1, m, dst => storeMany wide n (storeZero wide m dst) (dst + BitVec.ofNat 64 (width wide))

theorem store_rights (wide : Bool) (m : Arm64.Memory) (dst ptr : Address) (n : Nat) :
    (storeZero wide m dst).canWrite ptr n = m.canWrite ptr n := by
  cases wide <;> simp only [storeZero, Bool.false_eq_true, if_false, if_true,
    Memory.canWrite, Memory.write64, write8_allPerm]

theorem store_image (wide : Bool) {base dst : Address} {m : Arm64.Memory}
    (image : ImageLoaded base m) (separate : Separated base dst (width wide)) :
    ImageLoaded base (storeZero wide m dst) := by
  cases wide
  · exact retainImageByte 0 image separate
  · exact retainImageWord 0 image separate

end Libp2p.Zero.ARM64
