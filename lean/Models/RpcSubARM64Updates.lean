import Models.RpcSubARM64Events
import Models.RpcSubARM64Entry

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def readBitEvents (c : Call) : List Observation :=
  [(c.base+640,[.read (c.frame+72) 8])]

def readIndexEvents (c : Call) : List Observation :=
  [(c.base+652,[.read (c.frame+464) 8])]

def initRowEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+664,[.read (c.frame+104) 8]),
   (c.base+668,[]),
   (c.base+672,[.write (x) 8]),
   (c.base+676,[]),
   (c.base+680,[.write (x+8) 8]),
   (c.base+684,[.read (c.frame+128) 8]),
   (c.base+688,[.write (x+16) 8]),
   (c.base+692,[.read (c.frame+200) 8]),
   (c.base+696,[.write (x+24) 8])]

def startClearEvents (c : Call) : List Observation :=
  [(c.base+700,[]),
   (c.base+704,[]),
   (c.base+708,[])]

def clearWordEvents (c : Call) (y : Word) : List Observation :=
  [(c.base+712,[.write (y) 8]),
   (c.base+716,[]),
   (c.base+720,[])]

def startPublishEvents (c : Call) : List Observation :=
  [(c.base+732,[]),
   (c.base+736,[]),
   (c.base+740,[]),
   (c.base+744,[.read (c.frame+128) 8])]

def addOneEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+776,[.read (c.frame+104) 8]),
   (c.base+780,[.read (x+312) 8]),
   (c.base+784,[]),
   (c.base+788,[.write (x+312) 8])]

def setFlagsEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+792,[.read (c.frame+96) 8]),
   (c.base+796,[.read (x) 8]),
   (c.base+800,[]),
   (c.base+804,[.read (c.frame+80) 8]),
   (c.base+808,[]),
   (c.base+812,[]),
   (c.base+816,[.write (x) 8])]

def meshBitEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+824,[.read (c.frame+96) 8]),
   (c.base+828,[.read (x) 8]),
   (c.base+832,[])]

def removeArgsEvents (c : Call) : List Observation :=
  [(c.base+844,[.read (c.frame+104) 8]),
   (c.base+848,[.read (c.frame+40) 8]),
   (c.base+852,[.read (c.frame+16) 8]),
   (c.base+856,[])]

def dropFanoutEvents (c : Call) (x y : Word) : List Observation :=
  [(c.base+864,[.read (c.frame+96) 8]),
   (c.base+868,[.read (c.frame+104) 8]),
   (c.base+872,[.read (x) 8]),
   (c.base+876,[]),
   (c.base+880,[]),
   (c.base+884,[]),
   (c.base+888,[.read (y+296) 8]),
   (c.base+892,[]),
   (c.base+896,[.write (y+296) 8]),
   (c.base+900,[]),
   (c.base+904,[.write (x) 8])]

def dropSubscriberEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+908,[.read (x+312) 8]),
   (c.base+912,[]),
   (c.base+916,[.write (x+312) 8])]

def checkUnusedEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+920,[.read (x+8) 8]),
   (c.base+924,[.read (x+288) 8]),
   (c.base+928,[]),
   (c.base+932,[]),
   (c.base+936,[])]

def releaseEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+948,[.write (x) 8])]


end Libp2p.RpcSub.ARM64
