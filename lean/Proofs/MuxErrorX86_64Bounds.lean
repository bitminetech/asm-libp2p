import Proofs.MuxErrorX86_64Public
import Requirements.MuxErrorX86_64Equal

namespace Libp2p.MuxError.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel

theorem bounded {tr : Report} (run : Execution rights c s tr u) : Bounded c tr := by
  obtain ⟨_,_,_,l,_⟩ := run
  exact ⟨by simp [beginEvents,leadEvents,prepareEvents,closeCallEvents,restoreEvents], l.bound⟩


end Libp2p.MuxError.X86_64
