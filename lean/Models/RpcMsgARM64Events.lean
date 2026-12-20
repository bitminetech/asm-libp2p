import Models.RpcMsgARM64Entry

namespace Libp2p.RpcMsg.ARM64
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
   (c.base+100,[.write (c.frame+88) 8]),
   (c.base+104,[.write (c.frame+120) 8]),
   (c.base+108,[.write (c.frame+128) 8])]

def fieldArgsEvents (c : Call) : List Observation :=
  [(c.base+112,[.read (c.frame+16) 8]),
   (c.base+116,[.read (c.frame+56) 8]),
   (c.base+120,[]),
   (c.base+124,[]),
   (c.base+128,[]),
   (c.base+132,[.write (c.frame+144) 8]),
   (c.base+136,[.read (c.frame+64) 8]),
   (c.base+140,[.write (c.frame+152) 8]),
   (c.base+144,[])]

def fieldStatusEvents (c : Call) : List Observation :=
  [(c.base+152,[.read (c.frame+144) 8])]

def advanceFieldEvents (c : Call) : List Observation :=
  [(c.base+172,[.read (c.frame+56) 8]),
   (c.base+176,[.read (c.frame+64) 8]),
   (c.base+180,[.read (c.frame+184) 8]),
   (c.base+184,[]),
   (c.base+188,[.write (c.frame+64) 8]),
   (c.base+192,[]),
   (c.base+196,[.write (c.frame+56) 8])]

def fieldDataEvents (c : Call) : List Observation :=
  [(c.base+200,[.read (c.frame+152) 8]),
   (c.base+204,[.read (c.frame+160) 8]),
   (c.base+208,[.read (c.frame+168) 8])]

def captureTopicEvents (c : Call) : List Observation :=
  [(c.base+228,[]),
   (c.base+232,[.write (c.frame+120) 8]),
   (c.base+236,[.read (c.frame+176) 8]),
   (c.base+240,[.write (c.frame+128) 8])]

def captureDataEvents (c : Call) : List Observation :=
  [(c.base+264,[]),
   (c.base+268,[.write (c.frame+72) 8]),
   (c.base+272,[.read (c.frame+176) 8]),
   (c.base+276,[.write (c.frame+80) 8])]

def markSigningEvents (c : Call) : List Observation :=
  [(c.base+292,[]),
   (c.base+296,[.write (c.frame+88) 8])]

def getSizeEvents (c : Call) : List Observation :=
  [(c.base+304,[.read (c.frame+128) 8])]

def startTopicEvents (c : Call) : List Observation :=
  [(c.base+324,[.read (c.frame+16) 8]),
   (c.base+328,[.read (c.frame+120) 8]),
   (c.base+332,[]),
   (c.base+336,[]),
   (c.base+340,[.write (c.frame+192) 8])]

def hashArgsEvents (c : Call) : List Observation :=
  [(c.base+372,[]),
   (c.base+376,[]),
   (c.base+380,[])]

def findArgsEvents (c : Call) : List Observation :=
  [(c.base+388,[.read (c.frame+16) 8]),
   (c.base+392,[]),
   (c.base+396,[])]

def getIndexEvents (c : Call) : List Observation :=
  [(c.base+404,[.read (c.frame+464) 8])]

def stageOneEvents (c : Call) (x y : Word) : List Observation :=
  [(c.base+344,[.read (x) 1]),
   (c.base+348,[.write (y) 1])]

def copyDataOneEvents (c : Call) (x y : Word) : List Observation :=
  [(c.base+732,[.read (x) 1]),
   (c.base+736,[.write (y) 1])]

def publishOneEvents (c : Call) (x y : Word) : List Observation :=
  [(c.base+968,[.read (x) 1]),
   (c.base+972,[.write (y) 1])]

def stageIncEvents (c : Call) : List Observation :=
  [(c.base+352,[]),
   (c.base+356,[]),
   (c.base+360,[])]

def copyDataIncEvents (c : Call) : List Observation :=
  [(c.base+740,[]),
   (c.base+744,[]),
   (c.base+748,[])]

def publishIncEvents (c : Call) : List Observation :=
  [(c.base+976,[]),
   (c.base+980,[]),
   (c.base+984,[])]

def parsedEvents (c : Call) : List Observation :=
  [(c.base+156,[]),
   (c.base+160,[])]

def malformedEvents (c : Call) : List Observation :=
  [(c.base+164,[]),
   (c.base+168,[])]

def optionsEvents (c : Call) : List Observation :=
  [(c.base+212,[]),
   (c.base+216,[])]

def wrongWireEvents (c : Call) : List Observation :=
  [(c.base+220,[]),
   (c.base+224,[])]

def topicDoneEvents (c : Call) : List Observation :=
  [(c.base+244,[])]

def signingEvents (c : Call) : List Observation :=
  [(c.base+248,[]),
   (c.base+252,[])]

def wrongDataEvents (c : Call) : List Observation :=
  [(c.base+256,[]),
   (c.base+260,[])]

def dataDoneEvents (c : Call) : List Observation :=
  [(c.base+280,[])]

def extensionEvents (c : Call) : List Observation :=
  [(c.base+284,[]),
   (c.base+288,[])]

def signDoneEvents (c : Call) : List Observation :=
  [(c.base+300,[])]

def emptyTopicEvents (c : Call) : List Observation :=
  [(c.base+308,[]),
   (c.base+312,[])]

def longTopicEvents (c : Call) : List Observation :=
  [(c.base+316,[]),
   (c.base+320,[])]

def stageMoreEvents (c : Call) : List Observation :=
  [(c.base+364,[]),
   (c.base+368,[])]

def missingEvents (c : Call) : List Observation :=
  [(c.base+408,[]),
   (c.base+412,[])]

def inactiveEvents (c : Call) : List Observation :=
  [(c.base+448,[]),
   (c.base+452,[])]

def signedFieldEvents (c : Call) : List Observation :=
  [(c.base+460,[]),
   (c.base+464,[])]

def smallDataEvents (c : Call) : List Observation :=
  [(c.base+476,[]),
   (c.base+480,[])]

def rejectedEvents (c : Call) : List Observation :=
  [(c.base+520,[])]

def fullEvents (c : Call) : List Observation :=
  [(c.base+540,[]),
   (c.base+544,[])]

def vacantEvents (c : Call) : List Observation :=
  [(c.base+560,[]),
   (c.base+564,[])]

def nextSlotEvents (c : Call) : List Observation :=
  [(c.base+580,[])]

def enoughEvents (c : Call) : List Observation :=
  [(c.base+644,[]),
   (c.base+648,[])]

def overflowEvents (c : Call) : List Observation :=
  [(c.base+652,[])]

def exhaustedEvents (c : Call) : List Observation :=
  [(c.base+696,[]),
   (c.base+700,[])]

def zeroBytesEvents (c : Call) : List Observation :=
  [(c.base+716,[]),
   (c.base+720,[])]

def copyDataMoreEvents (c : Call) : List Observation :=
  [(c.base+752,[]),
   (c.base+756,[])]

def publishMoreEvents (c : Call) : List Observation :=
  [(c.base+988,[]),
   (c.base+992,[])]

def stageBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => stageOneEvents c x y ++ stageIncEvents c ++ stageMoreEvents c ++
      stageBytesEvents c (x+1) (y+1) k

def copyDataBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => copyDataOneEvents c x y ++ copyDataIncEvents c ++ copyDataMoreEvents c ++
      copyDataBytesEvents c (x+1) (y+1) k

def publishBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => publishOneEvents c x y ++ publishIncEvents c ++ publishMoreEvents c ++
      publishBytesEvents c (x+1) (y+1) k


end Libp2p.RpcMsg.ARM64
