import Models.RpcPartialRISCV64Events
import Models.RpcPartialRISCV64Decoder
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def flagEvents (c : Call) (ix : Nat) :=
  subscriptionEvents c ++ saveFlagsEvents c ix ++ topicRowEvents c ++ topicMaskEvents c ix

def filterEvents (c : Call) (f : Fields) :=
  let i := index c.a.q f
  getIndexEvents c ++ missingEvents c ++
    (if i = -1 then discardEvents c else
      flagEvents c i.toNat ++ wantedEvents c ++
        if c.a.q.topicFlags i.toNat &&& 4 = 0 then discardEvents c else [])

def deliveryEvents (c : Call) (f : Fields) :=
  filterEvents c f ++ remainingEvents c ++ nothingLeftEvents c

end Libp2p.RpcPartial.RISCV64
