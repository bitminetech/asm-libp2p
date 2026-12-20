import Models.RpcMsgRISCV64ExtraEvents
import Models.RpcMsgRISCV64Events
import Models.RpcMsgRISCV64Decoder
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def payloadEvents (c : Call) (f : Fields) :=
  dataDestEvents c ++ zeroBytesEvents c ++
    if f.payload.size = 0 then [] else
      dataStartEvents c ++ copyDataBytesEvents c (c.a.state+word (c.a.q.offset+f.payload.start))
        (c.a.state+heapResult (messageHeap c.a.q f)) (payload c.a.q f).length

def pendingEvents (c : Call) (j : Nat) :=
  let p := c.a.state+slot c.a.q j
  setHeaderEvents c p ++ setOwnerEvents c p ++ setBodyEvents c p ++ setTimeEvents c p ++
    eraseFirstEvents c p ++ eraseLastEvents c p

def deliveryEvents (c : Call) (f : Fields) :=
  updateCountEvents c ++ startActionEvents c c.a.dest ++ giveHandlesEvents c c.a.dest ++
    giveBodyEvents c c.a.dest ++ paddingEvents c c.a.dest (word (size f)) ++ nameStartEvents c ++
    publishBytesEvents c (c.frame+208) (c.a.dest+56) (topic c.a.q f).length

end Libp2p.RpcMsg.RISCV64
