import Models.RpcSubARM64Entry

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def leadEvents (c : Call) : List Observation :=
  [(c.base,[.write (c.frame+624) 8,.write (c.frame+632) 8]),
   (c.base+4,[]),
   (c.base+8,[]),
   (c.base+12,[.write (c.frame+16) 8]),
   (c.base+16,[.write (c.frame+24) 8]),
   (c.base+20,[.write (c.frame+32) 8]),
   (c.base+24,[.write (c.frame+40) 8])]

def peerAddressEvents (c : Call) : List Observation :=
  [(c.base+28,[.read (c.a.input) 8]),
   (c.base+32,[.read (c.a.state+1328) 8]),
   (c.base+36,[]),
   (c.base+40,[]),
   (c.base+44,[]),
   (c.base+48,[]),
   (c.base+52,[])]

def rememberPeerEvents (c : Call) : List Observation :=
  [(c.base+56,[.read (c.a.peer) 8]),
   (c.base+60,[]),
   (c.base+64,[]),
   (c.base+68,[.write (c.frame+48) 8]),
   (c.base+72,[.read (c.a.input+8) 8]),
   (c.base+76,[.write (c.frame+56) 8]),
   (c.base+80,[.read (c.a.input+16) 8]),
   (c.base+84,[.write (c.frame+64) 8])]

def emptyFieldsEvents (c : Call) : List Observation :=
  [(c.base+88,[]),
   (c.base+92,[.write (c.frame+72) 8]),
   (c.base+96,[.write (c.frame+80) 8]),
   (c.base+100,[.write (c.frame+120) 8]),
   (c.base+104,[.write (c.frame+128) 8])]

def fieldArgsEvents (c : Call) : List Observation :=
  [(c.base+108,[.read (c.frame+16) 8]),
   (c.base+112,[.read (c.frame+56) 8]),
   (c.base+116,[]),
   (c.base+120,[]),
   (c.base+124,[]),
   (c.base+128,[.write (c.frame+144) 8]),
   (c.base+132,[.read (c.frame+64) 8]),
   (c.base+136,[.write (c.frame+152) 8]),
   (c.base+140,[])]

def fieldStatusEvents (c : Call) : List Observation :=
  [(c.base+148,[.read (c.frame+144) 8])]

def advanceFieldEvents (c : Call) : List Observation :=
  [(c.base+168,[.read (c.frame+56) 8]),
   (c.base+172,[.read (c.frame+64) 8]),
   (c.base+176,[.read (c.frame+184) 8]),
   (c.base+180,[]),
   (c.base+184,[.write (c.frame+64) 8]),
   (c.base+188,[]),
   (c.base+192,[.write (c.frame+56) 8])]

def fieldDataEvents (c : Call) : List Observation :=
  [(c.base+196,[.read (c.frame+152) 8]),
   (c.base+200,[.read (c.frame+160) 8]),
   (c.base+204,[.read (c.frame+168) 8])]

def captureTopicEvents (c : Call) : List Observation :=
  [(c.base+224,[]),
   (c.base+228,[.write (c.frame+120) 8]),
   (c.base+232,[.read (c.frame+176) 8]),
   (c.base+236,[.write (c.frame+128) 8])]

def setTrueEvents (c : Call) : List Observation :=
  [(c.base+268,[])]

def captureSubEvents (c : Call) : List Observation :=
  [(c.base+272,[.write (c.frame+72) 8])]

def captureRequestEvents (c : Call) : List Observation :=
  [(c.base+296,[]),
   (c.base+300,[.write (c.frame+80) 8])]

def captureSupportEvents (c : Call) : List Observation :=
  [(c.base+316,[.read (c.frame+80) 8]),
   (c.base+320,[]),
   (c.base+324,[.write (c.frame+80) 8])]

def getSizeEvents (c : Call) : List Observation :=
  [(c.base+332,[.read (c.frame+128) 8])]

def startTopicEvents (c : Call) : List Observation :=
  [(c.base+352,[.read (c.frame+16) 8]),
   (c.base+356,[.read (c.frame+120) 8]),
   (c.base+360,[]),
   (c.base+364,[]),
   (c.base+368,[.write (c.frame+192) 8])]

def hashArgsEvents (c : Call) : List Observation :=
  [(c.base+400,[]),
   (c.base+404,[]),
   (c.base+408,[])]

def findArgsEvents (c : Call) : List Observation :=
  [(c.base+416,[.read (c.frame+16) 8]),
   (c.base+420,[]),
   (c.base+424,[])]

def getIndexEvents (c : Call) : List Observation :=
  [(c.base+432,[.read (c.frame+464) 8])]

def subscriptionEvents (c : Call) : List Observation :=
  [(c.base+512,[.read (c.frame+16) 8]),
   (c.base+516,[.read (c.frame+24) 8]),
   (c.base+520,[.read (c.a.input) 8]),
   (c.base+524,[.read (c.a.state+1352) 8]),
   (c.base+528,[]),
   (c.base+532,[]),
   (c.base+536,[]),
   (c.base+540,[.read (c.a.state+1360) 8]),
   (c.base+544,[]),
   (c.base+548,[]),
   (c.base+552,[.write (c.frame+96) 8])]

def topicRowEvents (c : Call) : List Observation :=
  [(c.base+556,[]),
   (c.base+560,[]),
   (c.base+564,[.read (c.a.state+1344) 8]),
   (c.base+568,[]),
   (c.base+572,[]),
   (c.base+576,[.write (c.frame+104) 8])]

def subscribedEvents (c : Call) (ix : Nat) : List Observation :=
  [(c.base+580,[.read ((c.a.sub ix)) 8]),
   (c.base+584,[]),
   (c.base+588,[.read (c.frame+72) 8])]

def notifyArgsEvents (c : Call) : List Observation :=
  [(c.base+612,[.write (c.frame+56) 8]),
   (c.base+616,[.read (c.frame+32) 8]),
   (c.base+620,[]),
   (c.base+624,[])]

def getSubscriptionEvents (c : Call) : List Observation :=
  [(c.base+444,[.read (c.frame+72) 8])]

def freeArgsEvents (c : Call) : List Observation :=
  [(c.base+456,[.read (c.frame+16) 8]),
   (c.base+460,[.read (c.a.state+1344) 8]),
   (c.base+464,[]),
   (c.base+468,[.read (c.a.state+1352) 8]),
   (c.base+472,[])]

def checkRowEvents (c : Call) (ix : Nat) : List Observation :=
  [(c.base+484,[.read ((c.a.topic ix)) 8])]

def advanceRowEvents (c : Call) : List Observation :=
  [(c.base+496,[]),
   (c.base+500,[]),
   (c.base+504,[])]

def stageOneEvents (c : Call) (x y : Word) : List Observation :=
  [(c.base+372,[.read (x) 1]),
   (c.base+376,[.write (y) 1])]

def publishOneEvents (c : Call) (x y : Word) : List Observation :=
  [(c.base+748,[.read (x) 1]),
   (c.base+752,[.write (y) 1])]

def stageIncEvents (c : Call) : List Observation :=
  [(c.base+380,[]),
   (c.base+384,[]),
   (c.base+388,[])]

def publishIncEvents (c : Call) : List Observation :=
  [(c.base+756,[]),
   (c.base+760,[]),
   (c.base+764,[])]

def parsedEvents (c : Call) : List Observation :=
  [(c.base+152,[]),
   (c.base+156,[])]

def malformedEvents (c : Call) : List Observation :=
  [(c.base+160,[]),
   (c.base+164,[])]

def optionsEvents (c : Call) : List Observation :=
  [(c.base+208,[]),
   (c.base+212,[])]

def wrongWireEvents (c : Call) : List Observation :=
  [(c.base+216,[]),
   (c.base+220,[])]

def topicDoneEvents (c : Call) : List Observation :=
  [(c.base+240,[])]

def nonScalarEvents (c : Call) : List Observation :=
  [(c.base+244,[]),
   (c.base+248,[])]

def partialOptionEvents (c : Call) : List Observation :=
  [(c.base+252,[]),
   (c.base+256,[])]

def cancelEvents (c : Call) : List Observation :=
  [(c.base+260,[]),
   (c.base+264,[])]

def subDoneEvents (c : Call) : List Observation :=
  [(c.base+276,[])]

def noOptionEvents (c : Call) : List Observation :=
  [(c.base+280,[]),
   (c.base+284,[])]

def notRequestEvents (c : Call) : List Observation :=
  [(c.base+288,[]),
   (c.base+292,[])]

def requestDoneEvents (c : Call) : List Observation :=
  [(c.base+304,[])]

def otherEvents (c : Call) : List Observation :=
  [(c.base+308,[]),
   (c.base+312,[])]

def supportDoneEvents (c : Call) : List Observation :=
  [(c.base+328,[])]

def emptyTopicEvents (c : Call) : List Observation :=
  [(c.base+336,[]),
   (c.base+340,[])]

def longTopicEvents (c : Call) : List Observation :=
  [(c.base+344,[]),
   (c.base+348,[])]

def stageMoreEvents (c : Call) : List Observation :=
  [(c.base+392,[]),
   (c.base+396,[])]

def foundEvents (c : Call) : List Observation :=
  [(c.base+436,[]),
   (c.base+440,[])]

def missingEvents (c : Call) : List Observation :=
  [(c.base+448,[]),
   (c.base+452,[])]

def fullEvents (c : Call) : List Observation :=
  [(c.base+476,[]),
   (c.base+480,[])]

def vacantEvents (c : Call) : List Observation :=
  [(c.base+488,[]),
   (c.base+492,[])]

def nextSlotEvents (c : Call) : List Observation :=
  [(c.base+508,[])]

def transitionEvents (c : Call) : List Observation :=
  [(c.base+592,[]),
   (c.base+596,[])]

def inactiveEvents (c : Call) : List Observation :=
  [(c.base+600,[]),
   (c.base+604,[])]

def refreshEvents (c : Call) : List Observation :=
  [(c.base+608,[])]

def overflowEvents (c : Call) : List Observation :=
  [(c.base+632,[]),
   (c.base+636,[])]

def publishMoreEvents (c : Call) : List Observation :=
  [(c.base+768,[]),
   (c.base+772,[])]

def departureEvents (c : Call) : List Observation :=
  [(c.base+644,[]),
   (c.base+648,[])]

def existingEvents (c : Call) : List Observation :=
  [(c.base+656,[]),
   (c.base+660,[])]

def clearMoreEvents (c : Call) : List Observation :=
  [(c.base+724,[]),
   (c.base+728,[])]

def updatedEvents (c : Call) : List Observation :=
  [(c.base+820,[])]

def offMeshEvents (c : Call) : List Observation :=
  [(c.base+836,[]),
   (c.base+840,[])]

def keepRowEvents (c : Call) : List Observation :=
  [(c.base+940,[]),
   (c.base+944,[])]

def stageBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => stageOneEvents c x y ++ stageIncEvents c ++ stageMoreEvents c ++
      stageBytesEvents c (x+1) (y+1) k

def publishBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => publishOneEvents c x y ++ publishIncEvents c ++ publishMoreEvents c ++
      publishBytesEvents c (x+1) (y+1) k


end Libp2p.RpcSub.ARM64
