import Proofs.ShellMoveReference
import Proofs.CopyRISCV64Equal
import Requirements.ShellMoveRISCV64Equal

namespace Libp2p.ShellMove.RISCV64

open Libp2p.Copy.RISCV64

theorem moves : MoveClaim := by
  intro p base arg src dst target inputs s used sent e descriptor valid
  have serial : ReferenceClaim := Libp2p.Copy.RISCV64.equal.reference
  obtain ⟨t,run,status,bytes,_⟩ := serial p base arg src dst target inputs s e
  have spec := compact (memoryView p s) src.toNat dst.toNat used sent valid
  unfold Expected at status bytes
  rw [descriptor,spec] at status bytes
  exact ⟨t,run,status,bytes⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have h := Libp2p.Copy.RISCV64.equal
  exact ⟨⟨h.reference,moves⟩,h.abi,h.memorySafety,h.termination,h.concurrency,
    h.publicTrace,h.disclosure,h.timing,h.effects⟩

#print axioms equal

end Libp2p.ShellMove.RISCV64
