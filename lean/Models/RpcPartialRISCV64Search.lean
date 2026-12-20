import Models.RpcPartialRISCV64Pack
import Models.RpcPartialRISCV64Digest
import Models.RpcPartialRISCV64Find
import Models.RpcPartialRISCV64Events
import Models.RpcPartialRISCV64Decoder
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



structure Search (c : Call) (p : Mapping) (f : Fields) (s t : Machine) : Prop where
  steps : ∃ a b d, Segment c.base c.caller s (packEvents c f) a ∧
    DigestRun c p (topic c.a.q f) a b ∧ Segment c.base c.caller b (locateEvents c) d ∧
    FindRun c p f d t

end Libp2p.RpcPartial.RISCV64
