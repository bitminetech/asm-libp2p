import Proofs.CopyRISCV64Equal
import Proofs.PeerDownRISCV64JobFrame

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem executeForPeerDown {p base arg src dst target inputs s}
    (entry : Entry p base arg src dst target inputs s) :
    ∃ t, Serial base arg src dst target p s t ∧
      Frame p ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ s t ∧
      Status t (Expected p s arg src dst).1 ∧ memoryView p t = (Expected p s arg src dst).2 := by
  obtain ⟨t, first, path, frame, status, output⟩ :=
    invoke_reference entry.boundary entry.code entry.pc entry.argument entry.source entry.destination
      entry.layout entry.descriptor entry.descriptorValid entry.descriptorAligned entry.sourceInput
      entry.stateInput entry.isolated entry.link entry.even entry.outside
  exact ⟨t, ⟨first, path.trace⟩, frame, status, output⟩


end Libp2p.Copy.RISCV64
