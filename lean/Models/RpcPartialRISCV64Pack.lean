import Models.RpcPartialRISCV64Events
import Models.RpcPartialRISCV64Decoder
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def packEvents (c : Call) (f : Fields) :=
  startTopicEvents c ++ stageBytesEvents c (c.a.state + word (c.a.q.offset+f.topic.start))
    (c.frame+208) (topic c.a.q f).length ++ hashArgsEvents c ++ digestCallEvents c
def locateEvents (c : Call) := findArgsEvents c ++ findCallEvents c

end Libp2p.RpcPartial.RISCV64
