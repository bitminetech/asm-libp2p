import Models.RpcSubRISCV64Pack
import Models.RpcSubRISCV64Digest
import Models.RpcSubRISCV64Find
import Models.RpcSubRISCV64Events
import Models.RpcSubRISCV64Decoder
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



structure Search (c : Call) (p : Mapping) (f : Fields) (s t : Machine) : Prop where
  steps : ∃ a b d, Segment c.base c.caller s (packEvents c f) a ∧
    DigestRun c p (topic c.a.q f) a b ∧ Segment c.base c.caller b (locateEvents c) d ∧
    FindRun c p f d t

end Libp2p.RpcSub.RISCV64
