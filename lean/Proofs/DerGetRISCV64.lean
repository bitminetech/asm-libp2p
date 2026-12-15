import Proofs.DerGetRISCV64Output
import Proofs.DerGetRISCV64Prefix

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Libp2p.DerGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.DerRAM.LinuxRAM Libp2p.DerRAM.WordRAM

theorem witness {l s} (h : Loaded l s) : ∃ t, Witness h t :=
  witnessFromPrefix h (verifyPrefix h)

theorem baseline : LinuxExpected :=
  complete (fun _ _ h => witness h)

end Libp2p.DerGet.RISCV64
