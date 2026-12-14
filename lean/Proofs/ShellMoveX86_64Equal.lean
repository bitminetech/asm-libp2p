import Proofs.ShellMoveReference
import Proofs.CopyX86_64Equal
import Requirements.ShellMoveX86_64Equal

namespace Libp2p.ShellMove.X86_64

open Libp2p.Copy.X86_64

theorem moves : MoveClaim := by
  intro base s used sent e descriptor valid
  have serial : ReferenceClaim := Libp2p.Copy.X86_64.equal.reference
  obtain ⟨t,run,⟨status,bytes⟩,_⟩ := serial base s 0 used e
  have spec := compact (byteView s.mem) s.regs.rsi.toNat s.regs.rdx.toNat used sent valid
  unfold expected at status bytes
  rw [descriptor,spec] at status bytes
  exact ⟨t,run,status,bytes⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have h := Libp2p.Copy.X86_64.equal
  exact ⟨⟨h.reference,moves⟩,h.abi,h.memorySafety,h.termination,h.concurrency,
    h.publicTrace,h.disclosure,h.timing,h.effects⟩

#print axioms equal

end Libp2p.ShellMove.X86_64
