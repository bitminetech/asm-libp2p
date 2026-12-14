import Proofs.ShellMoveAnyReference
import Proofs.CopyARM64Equal
import Requirements.ShellMoveAnyARM64Equal

namespace Libp2p.ShellMoveAny.ARM64

open Libp2p.Copy.ARM64

theorem moves : MoveClaim := by
  intro base s capacity used count e descriptor valid
  have serial : ReferenceClaim := Libp2p.Copy.ARM64.equal.reference
  obtain ⟨t,run,⟨status,bytes⟩,_⟩ := serial base s count capacity e
  have spec := append_payload (byteView s.mem) (s.readReg64 .x1).toNat (s.readReg64 .x2).toNat capacity used count valid
  unfold expected at status bytes
  rw [descriptor,spec] at status bytes
  exact ⟨t,run,status,bytes⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have h := Libp2p.Copy.ARM64.equal
  exact ⟨⟨h.reference,moves⟩,h.abi,h.memorySafety,h.termination,h.concurrency,
    h.publicTrace,h.disclosure,h.timing,h.effects⟩

#print axioms equal

end Libp2p.ShellMoveAny.ARM64
