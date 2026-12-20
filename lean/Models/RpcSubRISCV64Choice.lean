import Models.RpcSubRISCV64Events
import Models.RpcSubRISCV64Decoder
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def vacancyEvents (c : Call) (i : Nat) : List TopicFind.Entry → List Observation
  | [] => fullEvents c
  | e :: es => fullEvents c ++ checkRowEvents c i ++ vacantEvents c ++
    if e.used then advanceRowEvents c ++ nextSlotEvents c ++ vacancyEvents c (i+1) es else []

def choiceEvents (c : Call) (f : Fields) :=
  getIndexEvents c ++ foundEvents c ++
    if index c.a.q f = -1 then getSubscriptionEvents c ++ missingEvents c ++
      if f.subscribe = 0 then [] else freeArgsEvents c ++ vacancyEvents c 0 c.a.q.entries
    else []

end Libp2p.RpcSub.RISCV64
