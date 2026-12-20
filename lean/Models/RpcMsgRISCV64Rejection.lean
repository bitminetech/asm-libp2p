import Models.RpcMsgRISCV64Invalid
import Models.RpcMsgRISCV64ExtraEvents
import Models.RpcMsgRISCV64Events
import Models.RpcMsgRISCV64Decoder
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def rejectEvents (c : Call) := scoreArgsEvents c ++ invalidCallEvents c

structure Rejection (c : Call) (p : Mapping) (f : Fields) (s t : Machine) (es : InvalidTrace) : Prop where
  steps : ∃ a b, Segment c.base c.caller s (rejectEvents c) a ∧
    InvalidRun c p (index c.a.q f).toNat a b es ∧ Segment c.base c.caller b (rejectedEvents c) t

end Libp2p.RpcMsg.RISCV64
