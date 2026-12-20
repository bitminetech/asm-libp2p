import Models.RpcMsgRISCV64ExtraEvents
import Models.RpcMsgRISCV64Events
import Models.RpcMsgRISCV64Decoder
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def roomEvents (c : Call) (f : Fields) :=
  saveSlotEvents c ++ readSpaceEvents c ++ requiredEvents c ++ enoughEvents c ++
    if fits c.a.q f then allocArgsEvents c ++ allocCallEvents c else overflowEvents c

end Libp2p.RpcMsg.RISCV64
