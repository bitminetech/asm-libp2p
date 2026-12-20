import Models.RpcMsgARM64Entry

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def locateRowEvents (c : Call) : List Observation :=
  [(c.base+416,[.read (c.frame+16) 8]),
   (c.base+420,[.read (c.a.state+1344) 8]),
   (c.base+424,[]),
   (c.base+428,[]),
   (c.base+432,[]),
   (c.base+436,[])]

def inspectRowEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+440,[.read (x+8) 8]),
   (c.base+444,[])]

def readFlagEvents (c : Call) : List Observation :=
  [(c.base+456,[.read (c.frame+88) 8])]

def readLimitEvents (c : Call) : List Observation :=
  [(c.base+468,[.read (c.frame+80) 8]),
   (c.base+472,[.read (c.a.state+696) 8])]

def scoreArgsEvents (c : Call) : List Observation :=
  [(c.base+484,[.read (c.frame+24) 8]),
   (c.base+488,[.read (c.a.input) 8]),
   (c.base+492,[.write (c.frame+96) 8]),
   (c.base+496,[.read (c.frame+464) 8]),
   (c.base+500,[.write (c.frame+104) 8]),
   (c.base+504,[]),
   (c.base+508,[.write (c.frame+112) 8]),
   (c.base+512,[])]

def freeArgsEvents (c : Call) : List Observation :=
  [(c.base+524,[.read (c.a.state+1424) 8]),
   (c.base+528,[]),
   (c.base+532,[.read (c.a.state+1432) 8]),
   (c.base+536,[])]

def checkRowEvents (c : Call) (ix : Nat) : List Observation :=
  [(c.base+548,[.read ((c.a.state+slot c.a.q ix)) 8]),
   (c.base+552,[]),
   (c.base+556,[])]

def advanceRowEvents (c : Call) : List Observation :=
  [(c.base+568,[]),
   (c.base+572,[]),
   (c.base+576,[])]

def saveSlotHeadEvents (c : Call) : List Observation :=
  [(c.base+584,[.write (c.frame+96) 8]),
   (c.base+588,[]),
   (c.base+592,[])]

def saveSlotTailEvents (c : Call) : List Observation :=
  [(c.base+596,[]),
   (c.base+600,[.write (c.frame+104) 8])]

def saveSlotEvents (c : Call) := saveSlotHeadEvents c ++ saveSlotTailEvents c

def readSpaceEvents (c : Call) : List Observation :=
  [(c.base+604,[.read (c.frame+32) 8]),
   (c.base+608,[.read (c.a.actions) 8]),
   (c.base+612,[.read (c.a.actions+8) 8]),
   (c.base+616,[.read (c.a.actions+16) 8]),
   (c.base+620,[]),
   (c.base+624,[])]

def requiredEvents (c : Call) : List Observation :=
  [(c.base+628,[.read (c.frame+128) 8]),
   (c.base+632,[]),
   (c.base+636,[]),
   (c.base+640,[])]

def allocArgsEvents (c : Call) : List Observation :=
  [(c.base+656,[]),
   (c.base+660,[.write (c.frame+480) 8]),
   (c.base+664,[.write (c.frame+488) 8]),
   (c.base+668,[]),
   (c.base+672,[.write (c.frame+496) 8]),
   (c.base+676,[.read (c.frame+16) 8]),
   (c.base+680,[]),
   (c.base+684,[])]

def readOffEvents (c : Call) : List Observation :=
  [(c.base+692,[.read (c.frame+472) 8])]

def dataDestEvents (c : Call) : List Observation :=
  [(c.base+704,[.read (c.frame+16) 8]),
   (c.base+708,[]),
   (c.base+712,[.read (c.frame+80) 8])]

def dataStartEvents (c : Call) : List Observation :=
  [(c.base+724,[.read (c.frame+72) 8]),
   (c.base+728,[])]

def setHeaderHeadEvents (c : Call) : List Observation :=
  [(c.base+760,[.read (c.frame+96) 8]),
   (c.base+764,[.read (c.frame+104) 8]),
   (c.base+768,[]),
   (c.base+772,[]),
   (c.base+776,[])]

def setHeaderTailEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+780,[]),
   (c.base+784,[.write (x) 8])]

def setHeaderEvents (c : Call) (x : Word) := setHeaderHeadEvents c ++ setHeaderTailEvents c x

def setOwnerEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+788,[.read (c.frame+24) 8]),
   (c.base+792,[.read (c.a.input) 8]),
   (c.base+796,[.write (x+8) 8]),
   (c.base+800,[.read (c.frame+464) 8]),
   (c.base+804,[.write (x+16) 8])]

def setBodyEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+808,[.read (c.frame+472) 8]),
   (c.base+812,[.write (x+24) 8]),
   (c.base+816,[.read (c.frame+80) 8]),
   (c.base+820,[.write (x+32) 8])]

def setTimeEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+824,[.read (c.frame+40) 8]),
   (c.base+828,[.read (c.a.now) 8]),
   (c.base+832,[.write (x+40) 8])]

def eraseFirstEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+836,[]),
   (c.base+840,[.write (x+48) 8]),
   (c.base+844,[.write (x+56) 8]),
   (c.base+848,[.write (x+64) 8])]

def eraseLastEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+852,[.write (x+72) 8]),
   (c.base+856,[.write (x+80) 8]),
   (c.base+860,[.write (x+88) 8])]

def updateCountEvents (c : Call) : List Observation :=
  [(c.base+864,[.read (c.frame+32) 8]),
   (c.base+868,[.read (c.frame+496) 8]),
   (c.base+872,[.write (c.a.actions+16) 8])]

def startActionEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+876,[.read (c.frame+480) 8]),
   (c.base+880,[.read (c.frame+488) 8]),
   (c.base+884,[.write (x) 8]),
   (c.base+888,[]),
   (c.base+892,[.write (x+8) 8])]

def giveHandlesEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+896,[.read (c.frame+104) 8]),
   (c.base+900,[.write (x+16) 8]),
   (c.base+904,[.read (c.frame+48) 8]),
   (c.base+908,[.write (x+24) 8])]

def giveBodyEvents (c : Call) (x : Word) : List Observation :=
  [(c.base+912,[.read (c.frame+472) 8]),
   (c.base+916,[.write (x+32) 8]),
   (c.base+920,[.read (c.frame+80) 8]),
   (c.base+924,[.write (x+40) 8]),
   (c.base+928,[.read (c.frame+128) 8]),
   (c.base+932,[.write (x+48) 8])]

def paddingEvents (c : Call) (x y : Word) : List Observation :=
  [(c.base+936,[]),
   (c.base+940,[]),
   (c.base+944,[]),
   (c.base+948,[.write (((y + x) - 8)) 8])]

def nameStartEvents (c : Call) : List Observation :=
  [(c.base+952,[]),
   (c.base+956,[]),
   (c.base+960,[]),
   (c.base+964,[.read (c.frame+128) 8])]


end Libp2p.RpcMsg.ARM64
