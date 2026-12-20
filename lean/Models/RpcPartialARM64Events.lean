import Models.RpcPartialARM64Entry

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def leadEvents (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.write (c.frame+16) 8]),
   (c.base+12,[.write (c.frame+24) 8]),
   (c.base+16,[.write (c.frame+32) 8]),
   (c.base+20,[.write (c.frame+40) 8])]

def getConfigEvents (c : Call) : List Observation :=
  [(c.base+24,[.read (c.a.state+1216) 8])]

def peerAddressEvents (c : Call) : List Observation :=
  [(c.base+36,[.read (c.a.input) 8]),
   (c.base+40,[.read (c.a.state+1328) 8]),
   (c.base+44,[]),
   (c.base+48,[]),
   (c.base+52,[]),
   (c.base+56,[]),
   (c.base+60,[])]

def peerMaskEvents (c : Call) : List Observation :=
  [(c.base+64,[.read (c.a.peer+72) 8]),
   (c.base+68,[])]

def rememberPeerEvents (c : Call) : List Observation :=
  [(c.base+80,[.read (c.a.peer) 8]),
   (c.base+84,[]),
   (c.base+88,[]),
   (c.base+92,[.write (c.frame+48) 8]),
   (c.base+96,[.read (c.a.input+8) 8]),
   (c.base+100,[.write (c.frame+56) 8]),
   (c.base+104,[.read (c.a.input+16) 8]),
   (c.base+108,[.write (c.frame+64) 8])]

def emptyFieldsEvents (c : Call) : List Observation :=
  [(c.base+112,[]),
   (c.base+116,[.write (c.frame+72) 8]),
   (c.base+120,[.write (c.frame+80) 8]),
   (c.base+124,[.write (c.frame+88) 8]),
   (c.base+128,[.write (c.frame+96) 8]),
   (c.base+132,[.write (c.frame+104) 8]),
   (c.base+136,[.write (c.frame+112) 8]),
   (c.base+140,[.write (c.frame+120) 8]),
   (c.base+144,[.write (c.frame+128) 8]),
   (c.base+148,[.write (c.frame+136) 8])]

def fieldArgsEvents (c : Call) : List Observation :=
  [(c.base+152,[.read (c.frame+16) 8]),
   (c.base+156,[.read (c.frame+56) 8]),
   (c.base+160,[]),
   (c.base+164,[]),
   (c.base+168,[]),
   (c.base+172,[.write (c.frame+144) 8]),
   (c.base+176,[.read (c.frame+64) 8]),
   (c.base+180,[.write (c.frame+152) 8]),
   (c.base+184,[])]

def fieldStatusEvents (c : Call) : List Observation :=
  [(c.base+192,[.read (c.frame+144) 8])]

def advanceFieldEvents (c : Call) : List Observation :=
  [(c.base+212,[.read (c.frame+56) 8]),
   (c.base+216,[.read (c.frame+64) 8]),
   (c.base+220,[.read (c.frame+184) 8]),
   (c.base+224,[]),
   (c.base+228,[.write (c.frame+64) 8]),
   (c.base+232,[]),
   (c.base+236,[.write (c.frame+56) 8]),
   (c.base+240,[.read (c.frame+160) 8])]

def bytesFieldEvents (c : Call) : List Observation :=
  [(c.base+252,[.read (c.frame+152) 8]),
   (c.base+256,[.read (c.frame+168) 8]),
   (c.base+260,[]),
   (c.base+264,[.read (c.frame+176) 8])]

def captureMetadataEvents (c : Call) : List Observation :=
  [(c.base+300,[.write (c.frame+104) 8]),
   (c.base+304,[.write (c.frame+112) 8])]

def captureTopicEvents (c : Call) : List Observation :=
  [(c.base+312,[.write (c.frame+120) 8]),
   (c.base+316,[.write (c.frame+128) 8])]

def captureGroupEvents (c : Call) : List Observation :=
  [(c.base+324,[.write (c.frame+72) 8]),
   (c.base+328,[.write (c.frame+80) 8])]

def captureMessageEvents (c : Call) : List Observation :=
  [(c.base+336,[.write (c.frame+88) 8]),
   (c.base+340,[.write (c.frame+96) 8])]

def getGroupEvents (c : Call) : List Observation :=
  [(c.base+348,[.read (c.frame+72) 8])]

def getSizeEvents (c : Call) : List Observation :=
  [(c.base+360,[.read (c.frame+128) 8])]

def startTopicEvents (c : Call) : List Observation :=
  [(c.base+380,[.read (c.frame+16) 8]),
   (c.base+384,[.read (c.frame+120) 8]),
   (c.base+388,[]),
   (c.base+392,[]),
   (c.base+396,[.write (c.frame+192) 8])]

def hashArgsEvents (c : Call) : List Observation :=
  [(c.base+428,[]),
   (c.base+432,[]),
   (c.base+436,[])]

def findArgsEvents (c : Call) : List Observation :=
  [(c.base+444,[.read (c.frame+16) 8]),
   (c.base+448,[]),
   (c.base+452,[])]

def getIndexEvents (c : Call) : List Observation :=
  [(c.base+460,[.read (c.frame+464) 8])]

def subscriptionEvents (c : Call) : List Observation :=
  [(c.base+472,[.read (c.frame+16) 8]),
   (c.base+476,[.read (c.frame+24) 8]),
   (c.base+480,[.read (c.a.input) 8]),
   (c.base+484,[.read (c.a.state+1352) 8]),
   (c.base+488,[]),
   (c.base+492,[]),
   (c.base+496,[]),
   (c.base+500,[.read (c.a.state+1360) 8]),
   (c.base+504,[]),
   (c.base+508,[])]

def saveFlagsEvents (c : Call) (ix : Nat) : List Observation :=
  [(c.base+512,[.read ((c.a.sub ix)) 8]),
   (c.base+516,[]),
   (c.base+520,[]),
   (c.base+524,[.write (c.frame+136) 8])]

def topicRowEvents (c : Call) : List Observation :=
  [(c.base+528,[]),
   (c.base+532,[]),
   (c.base+536,[.read (c.a.state+1344) 8]),
   (c.base+540,[]),
   (c.base+544,[])]

def topicMaskEvents (c : Call) (ix : Nat) : List Observation :=
  [(c.base+548,[.read ((c.a.topic ix)+8) 8]),
   (c.base+552,[])]

def discardEvents (c : Call) : List Observation :=
  [(c.base+564,[]),
   (c.base+568,[.write (c.frame+96) 8])]

def remainingEvents (c : Call) : List Observation :=
  [(c.base+572,[.read (c.frame+112) 8]),
   (c.base+576,[.read (c.frame+96) 8]),
   (c.base+580,[])]

def actionArgsEvents (c : Call) : List Observation :=
  [(c.base+592,[.read (c.frame+32) 8]),
   (c.base+596,[.read (c.a.actions+8) 8]),
   (c.base+600,[.read (c.a.actions+16) 8]),
   (c.base+604,[]),
   (c.base+608,[]),
   (c.base+612,[.write (c.frame+488) 8]),
   (c.base+616,[.read (c.frame+128) 8]),
   (c.base+620,[]),
   (c.base+624,[]),
   (c.base+628,[.write (c.frame+472) 8]),
   (c.base+632,[]),
   (c.base+636,[.write (c.frame+480) 8]),
   (c.base+640,[])]

def firstWordsEvents (c : Call) : List Observation :=
  [(c.base+656,[.read (c.frame+488) 8]),
   (c.base+660,[.read (c.frame+48) 8]),
   (c.base+664,[.write (c.a.dest+16) 8]),
   (c.base+668,[.read (c.frame+136) 8]),
   (c.base+672,[.write (c.a.dest+24) 8]),
   (c.base+676,[.read (c.frame+128) 8]),
   (c.base+680,[.write (c.a.dest+32) 8])]

def groupWordsEvents (c : Call) : List Observation :=
  [(c.base+684,[.read (c.frame+72) 8]),
   (c.base+688,[.write (c.a.dest+40) 8]),
   (c.base+692,[.read (c.frame+80) 8]),
   (c.base+696,[.write (c.a.dest+48) 8]),
   (c.base+700,[.read (c.frame+112) 8]),
   (c.base+704,[.write (c.a.dest+64) 8])]

def metadataOffsetEvents (c : Call) : List Observation :=
  [(c.base+716,[.read (c.frame+104) 8]),
   (c.base+720,[.write (c.a.dest+56) 8])]

def messageSizeEvents (c : Call) : List Observation :=
  [(c.base+724,[.read (c.frame+96) 8]),
   (c.base+728,[.write (c.a.dest+80) 8])]

def messageOffsetEvents (c : Call) : List Observation :=
  [(c.base+740,[.read (c.frame+88) 8]),
   (c.base+744,[.write (c.a.dest+72) 8])]

def startNameEvents (c : Call) : List Observation :=
  [(c.base+748,[]),
   (c.base+752,[]),
   (c.base+756,[]),
   (c.base+760,[.read (c.frame+128) 8])]

def oneEvents (c : Call) : List Observation :=
  [(c.base+792,[])]

def zeroResultEvents (c : Call) : List Observation :=
  [(c.base+800,[])]

def saveOutcomeEvents (c : Call) : List Observation :=
  [(c.base+804,[.read (c.frame+40) 8]),
   (c.base+808,[.write (c.a.retained) 8])]

def stageOneEvents (c : Call) (x y : Word) : List Observation :=
  [(c.base+400,[.read (x) 1]),
   (c.base+404,[.write (y) 1])]

def publishOneEvents (c : Call) (x y : Word) : List Observation :=
  [(c.base+764,[.read (x) 1]),
   (c.base+768,[.write (y) 1])]

def stageIncEvents (c : Call) : List Observation :=
  [(c.base+408,[]),
   (c.base+412,[]),
   (c.base+416,[])]

def publishIncEvents (c : Call) : List Observation :=
  [(c.base+772,[]),
   (c.base+776,[]),
   (c.base+780,[])]

def disabledEvents (c : Call) : List Observation :=
  [(c.base+28,[]),
   (c.base+32,[])]

def unsupportedEvents (c : Call) : List Observation :=
  [(c.base+72,[]),
   (c.base+76,[])]

def parsedEvents (c : Call) : List Observation :=
  [(c.base+196,[]),
   (c.base+200,[])]

def malformedEvents (c : Call) : List Observation :=
  [(c.base+204,[]),
   (c.base+208,[])]

def scalarEvents (c : Call) : List Observation :=
  [(c.base+244,[]),
   (c.base+248,[])]

def isTopicEvents (c : Call) : List Observation :=
  [(c.base+268,[]),
   (c.base+272,[])]

def isGroupEvents (c : Call) : List Observation :=
  [(c.base+276,[]),
   (c.base+280,[])]

def isMessageEvents (c : Call) : List Observation :=
  [(c.base+284,[]),
   (c.base+288,[])]

def unknownEvents (c : Call) : List Observation :=
  [(c.base+292,[]),
   (c.base+296,[])]

def metadataDoneEvents (c : Call) : List Observation :=
  [(c.base+308,[])]

def topicDoneEvents (c : Call) : List Observation :=
  [(c.base+320,[])]

def groupDoneEvents (c : Call) : List Observation :=
  [(c.base+332,[])]

def messageDoneEvents (c : Call) : List Observation :=
  [(c.base+344,[])]

def absentGroupEvents (c : Call) : List Observation :=
  [(c.base+352,[]),
   (c.base+356,[])]

def emptyTopicEvents (c : Call) : List Observation :=
  [(c.base+364,[]),
   (c.base+368,[])]

def longTopicEvents (c : Call) : List Observation :=
  [(c.base+372,[]),
   (c.base+376,[])]

def stageMoreEvents (c : Call) : List Observation :=
  [(c.base+420,[]),
   (c.base+424,[])]

def missingEvents (c : Call) : List Observation :=
  [(c.base+464,[]),
   (c.base+468,[])]

def wantedEvents (c : Call) : List Observation :=
  [(c.base+556,[]),
   (c.base+560,[])]

def nothingLeftEvents (c : Call) : List Observation :=
  [(c.base+584,[]),
   (c.base+588,[])]

def overflowEvents (c : Call) : List Observation :=
  [(c.base+648,[]),
   (c.base+652,[])]

def emptyMetadataEvents (c : Call) : List Observation :=
  [(c.base+708,[]),
   (c.base+712,[])]

def emptyMessageEvents (c : Call) : List Observation :=
  [(c.base+732,[]),
   (c.base+736,[])]

def publishMoreEvents (c : Call) : List Observation :=
  [(c.base+784,[]),
   (c.base+788,[])]

def acceptedEvents (c : Call) : List Observation :=
  [(c.base+796,[])]

def stageBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => stageOneEvents c x y ++ stageIncEvents c ++ stageMoreEvents c ++
      stageBytesEvents c (x+1) (y+1) k

def publishBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => publishOneEvents c x y ++ publishIncEvents c ++ publishMoreEvents c ++
      publishBytesEvents c (x+1) (y+1) k


end Libp2p.RpcPartial.ARM64
