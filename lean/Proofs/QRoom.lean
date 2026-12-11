import Requirements.QRoom
import Proofs.ShellRoomARM64Equal
import Proofs.ShellRoomX86_64Equal
import Proofs.ShellRoomRISCV64Equal

namespace Libp2p.QRoom

theorem capacity : CapacityClaim := by
  intro h invariant
  obtain ⟨offset, fits, _⟩ := invariant
  have bound : h.size.toNat - headerBytes - h.count.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)) h.size.isLt
  have room : (reference h).toNat = h.size.toNat - headerBytes - h.count.toNat := by
    simp only [reference, ShellRoom.reference, offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have headerFits : BitVec.ofNat 64 headerBytes ≤ h.size := by
    change (BitVec.ofNat 64 headerBytes).toNat ≤ h.size.toNat
    have fixed : (BitVec.ofNat 64 headerBytes).toNat = 24 := by decide
    unfold headerBytes at fits
    omega
  have headerWord : (BitVec.ofNat 64 headerBytes).toNat = headerBytes := by decide
  have countFits : h.count ≤ h.size - BitVec.ofNat 64 headerBytes := by
    change h.count.toNat ≤ (h.size - BitVec.ofNat 64 headerBytes).toNat
    rw [BitVec.toNat_sub_of_le headerFits, headerWord]
    omega
  refine ⟨?_, room, by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [room, BitVec.toNat_sub_of_le countFits, BitVec.toNat_sub_of_le headerFits, headerWord]

private theorem equalOfByteList {byteList : Discv5.Baseline.Requirements}
    (proved : Discv5.Baseline.Equal byteList) : Discv5.Baseline.Equal (forEvents byteList) where
  reference := ⟨proved.reference, capacity⟩
  abi := proved.abi
  memorySafety := proved.memorySafety
  termination := proved.termination
  concurrency := proved.concurrency
  publicTrace := proved.publicTrace
  disclosure := proved.disclosure
  timing := proved.timing
  effects := proved.effects

theorem ARM64.equal : Discv5.Baseline.Equal ARM64.requirements :=
  equalOfByteList ShellRoom.ARM64.equal

theorem X86_64.equal : Discv5.Baseline.Equal X86_64.requirements :=
  equalOfByteList ShellRoom.X86_64.equal

theorem RISCV64.equal : Discv5.Baseline.Equal RISCV64.requirements :=
  equalOfByteList ShellRoom.RISCV64.equal

end Libp2p.QRoom
