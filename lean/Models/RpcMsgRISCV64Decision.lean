import Models.RpcMsgRISCV64ExtraEvents
import Models.RpcMsgRISCV64Events
import Models.RpcMsgRISCV64Decoder
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def decisionEvents (c : Call) (f : Fields) :=
  getIndexEvents c ++ missingEvents c ++
    if index c.a.q f = -1 then [] else
      locateRowEvents c ++ inspectRowEvents c (c.a.topic (index c.a.q f).toNat) ++ inactiveEvents c

def inspectSigningEvents (c : Call) (f : Fields) :=
  readFlagEvents c ++ signedFieldEvents c ++
    if f.signing = 0 then readLimitEvents c ++ smallDataEvents c else []

end Libp2p.RpcMsg.RISCV64
