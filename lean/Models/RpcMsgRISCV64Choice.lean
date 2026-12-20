import Models.RpcMsgRISCV64ExtraEvents
import Models.RpcMsgRISCV64Events
import Models.RpcMsgRISCV64Decoder
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def vacancyEvents (c : Call) (i : Nat) : List Word → List Observation
  | [] => fullEvents c
  | e :: es => fullEvents c ++ checkRowEvents c i ++ vacantEvents c ++
    if e >>> 32 = 0 then [] else advanceRowEvents c ++ nextSlotEvents c ++ vacancyEvents c (i+1) es

def choiceEvents (c : Call) := freeArgsEvents c ++ vacancyEvents c 0 c.a.q.heads

end Libp2p.RpcMsg.RISCV64
