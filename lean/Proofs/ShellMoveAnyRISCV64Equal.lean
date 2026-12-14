import Proofs.ShellMoveAnyReference
import Proofs.CopyRISCV64Equal
import Requirements.ShellMoveAnyRISCV64Equal

namespace Libp2p.ShellMoveAny.RISCV64

open Libp2p.Copy.RISCV64

theorem moves : MoveClaim := by
  intro p base arg src dst target inputs s capacity used count e descriptor valid
  have serial : ReferenceClaim := Libp2p.Copy.RISCV64.equal.reference
  obtain ⟨t,run,status,bytes,_⟩ := serial p base arg src dst target inputs s e
  have spec := append_payload (memoryView p s) src.toNat dst.toNat capacity used count valid
  unfold Expected at status bytes
  rw [descriptor,spec] at status bytes
  exact ⟨t,run,status,bytes⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have h := Libp2p.Copy.RISCV64.equal
  exact ⟨⟨h.reference,moves⟩,h.abi,h.memorySafety,h.termination,h.concurrency,
    h.publicTrace,h.disclosure,h.timing,h.effects⟩

#print axioms equal

end Libp2p.ShellMoveAny.RISCV64
