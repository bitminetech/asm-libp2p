import Models.RpcSubRISCV64Updates
import Models.RpcSubRISCV64Events
import Models.RpcSubRISCV64Decoder
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def clearEvents (c : Call) (p : Word) : Nat → List Observation
  | 0 => []
  | n+1 => clearWordEvents c p ++ clearMoreEvents c ++ clearEvents c (p+8) n

def installEvents (c : Call) (f : Fields) (ix : Nat) :=
  let row := c.a.topic ix
  initRowEvents c row ++ startClearEvents c ++ clearEvents c (row+32) 53 ++
    startPublishEvents c ++ publishBytesEvents c (c.frame+208) (row+32) (topic c.a.q f).length

def refreshEventsAt (c : Call) (ix : Nat) := setFlagsEvents c (c.a.sub ix) ++ updatedEvents c
def joinEvents (c : Call) (f : Fields) (ix : Nat) :=
  readIndexEvents c ++ existingEvents c ++
    (if index c.a.q f = -1 then installEvents c f ix else []) ++
    addOneEvents c (c.a.topic ix) ++ refreshEventsAt c ix
def classifyEvents (c : Call) := readBitEvents c ++ departureEvents c

end Libp2p.RpcSub.RISCV64
