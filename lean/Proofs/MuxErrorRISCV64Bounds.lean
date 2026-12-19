import Proofs.MuxErrorRISCV64Public
import Requirements.MuxErrorRISCV64Equal
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : sites.all (fun s => timingSafe s.scalar) = true := by
  decide +kernel

theorem bounded {tr : Report} (run : Execution c p s tr u) : Bounded c tr := by
  obtain ⟨_,_,_,l,_⟩ := run
  exact ⟨by simp [beginEvents,leadEvents,prepareEvents,closeCallEvents,restoreEvents], l.bound⟩


end Libp2p.MuxError.RISCV64
