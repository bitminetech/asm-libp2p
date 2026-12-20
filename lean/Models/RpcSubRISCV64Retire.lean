import Models.RpcSubDeparture
import Models.RpcSubRISCV64Updates
import Models.RpcSubRISCV64Leave
import Models.RpcSubRISCV64Events
import Models.RpcSubRISCV64Decoder
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def meshEvents (c : Call) (i : Nat) := meshBitEvents c (c.a.sub i) ++ offMeshEvents c
def removeEvents (c : Call) := removeArgsEvents c ++ removeCallEvents c
def tidyEvents (c : Call) (i : Nat) :=
  dropFanoutEvents c (c.a.sub i) (c.a.topic i) ++ dropSubscriberEvents c (c.a.topic i) ++
    checkUnusedEvents c (c.a.topic i) ++ keepRowEvents c ++
    if unused c.a.q i then releaseEvents c (c.a.topic i) else []

end Libp2p.RpcSub.RISCV64
