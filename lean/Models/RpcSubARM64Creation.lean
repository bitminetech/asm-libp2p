import Models.RpcSubARM64Updates
import Models.RpcSubARM64Events
import Models.RpcSubARM64Decoder

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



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

end Libp2p.RpcSub.ARM64
