import Models.RpcSubRISCV64Events
import Models.RpcSubRISCV64Decoder
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def flagEvents (c : Call) (ix : Nat) :=
  subscriptionEvents c ++ topicRowEvents c ++ subscribedEvents c ix

def compareEvents (c : Call) (f : Fields) (ix : Nat) :=
  flagEvents c ix ++ transitionEvents c ++
    if member c.a.q ix &&& 1 = f.subscribe then
      inactiveEvents c ++ if f.subscribe = 0 then [] else refreshEvents c
    else []

end Libp2p.RpcSub.RISCV64
