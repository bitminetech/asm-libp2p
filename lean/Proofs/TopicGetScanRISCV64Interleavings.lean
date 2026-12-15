import Models.TopicGetScanRISCV64Schedule

namespace Libp2p.TopicGet.Scan.RISCV64
open Libp2p.TopicFind

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte applyPeerWrites)

theorem applyPeerWrites_regs (s : Machine) (writes : List (Address × BitVec 8)) :
    (applyPeerWrites s writes).regs = s.regs := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact ih (patchByte s w.1 w.2)


end Libp2p.TopicGet.Scan.RISCV64
