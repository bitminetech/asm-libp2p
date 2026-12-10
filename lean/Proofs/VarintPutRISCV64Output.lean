import Proofs.VarintPutRISCV64Replay

namespace Libp2p.VarintPut.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- A sequence of virtual byte writes cannot change a physically disjoint byte. -/
theorem patchBytes_view_outside (p : Placement) (s : Machine) (address query : Address)
    (bytes : List (BitVec 8))
    (apart : ∀ i, i < bytes.length →
      p.physical (address + BitVec.ofNat 64 i) ≠ p.physical query) :
    (p.view (patchBytes p s address bytes)).byteAt query = (p.view s).byteAt query := by
  induction bytes generalizing s address with
  | nil => rfl
  | cons head tail ih =>
    have headApart : p.physical address ≠ p.physical query := by
      simpa using apart 0 (by simp)
    have tailApart : ∀ i, i < tail.length →
        p.physical (address + 1#64 + BitVec.ofNat 64 i) ≠ p.physical query := by
      intro i hi
      have h := apart (i + 1) (by simp; omega)
      rw [BitVec.ofNat_add] at h
      change p.physical (address + (BitVec.ofNat 64 i + 1#64)) ≠ p.physical query at h
      rw [BitVec.add_comm (BitVec.ofNat 64 i) 1#64, ← BitVec.add_assoc] at h
      exact h
    change (p.view (patchBytes p (patchByte s (p.physical address) head) (address + 1#64) tail)).byteAt query = _
    rw [ih _ _ tailApart]
    exact p.view_insert_other s address query head headApart

end Libp2p.VarintPut.RISCV64
