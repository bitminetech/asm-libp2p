import Models.MplexFrameARM64Entry

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def leadEvents (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.write (c.frame+16) 8]),
   (c.base+12,[.write (c.frame+24) 8]),
   (c.base+16,[.write (c.frame+32) 8]),
   (c.base+20,[.write (c.frame+56) 8])]

def getLengthEvents (c : Call) : List Observation :=
  [(c.base+24,[.read (c.a.input) 8]),
   (c.base+28,[.write (c.frame+48) 8]),
   (c.base+32,[.read (c.a.input+16) 8]),
   (c.base+36,[]),
   (c.base+40,[]),
   (c.base+44,[])]

def getIDEvents (c : Call) : List Observation :=
  [(c.base+56,[.read (c.a.input+8) 8]),
   (c.base+60,[])]

def getFlagEvents (c : Call) : List Observation :=
  [(c.base+72,[.read (c.a.input+8) 8]),
   (c.base+76,[])]

def initFrameEvents (c : Call) : List Observation :=
  [(c.base+88,[]),
   (c.base+92,[.write (c.a.connection+1472) 8]),
   (c.base+96,[]),
   (c.base+100,[.write (c.a.connection+1464) 8]),
   (c.base+104,[]),
   (c.base+108,[.write (c.a.connection+1480) 8])]

def findArgsEvents (c : Call) : List Observation :=
  [(c.base+112,[.read (c.a.connection+1520) 8]),
   (c.base+116,[.write (c.frame+64) 8]),
   (c.base+120,[.read (c.a.input+8) 8]),
   (c.base+124,[]),
   (c.base+128,[.write (c.frame+72) 8]),
   (c.base+132,[]),
   (c.base+136,[.write (c.frame+80) 8]),
   (c.base+140,[]),
   (c.base+144,[])]

def getMatchEvents (c : Call) : List Observation :=
  [(c.base+152,[.read (c.frame+56) 8]),
   (c.base+156,[.read (c.a.input+8) 8]),
   (c.base+160,[]),
   (c.base+164,[.read (c.frame+88) 8])]

def createArgsEvents (c : Call) : List Observation :=
  [(c.base+184,[.read (c.frame+16) 8]),
   (c.base+188,[.read (c.frame+48) 8]),
   (c.base+192,[.write (c.frame+64) 8]),
   (c.base+196,[]),
   (c.base+200,[])]

def getSlotEvents (c : Call) : List Observation :=
  [(c.base+208,[.read (c.frame+88) 8])]

def resetWordsEvents (c : Call) : List Observation :=
  [(c.base+220,[.read (c.frame+16) 8]),
   (c.base+224,[.read (c.frame+48) 8]),
   (c.base+228,[]),
   (c.base+232,[.read (c.frame+56) 8]),
   (c.base+236,[.read (c.a.input+8) 8]),
   (c.base+240,[]),
   (c.base+244,[.write (c.frame+64) 8]),
   (c.base+248,[]),
   (c.base+252,[.write (c.frame+72) 8])]

def resetArgsEvents (c : Call) : List Observation :=
  [(c.base+256,[.read (c.frame+72) 8]),
   (c.base+260,[])]

def indexArgsEvents (c : Call) : List Observation :=
  [(c.base+280,[.read (c.frame+16) 8]),
   (c.base+284,[]),
   (c.base+288,[])]

def setIndexEvents (c : Call) : List Observation :=
  [(c.base+296,[.read (c.frame+16) 8]),
   (c.base+300,[.read (c.frame+48) 8]),
   (c.base+304,[]),
   (c.base+308,[.read (c.frame+96) 8]),
   (c.base+312,[.write (c.a.connection+1464) 8])]

def dataFlagEvents (c : Call) : List Observation :=
  [(c.base+316,[.read (c.frame+56) 8]),
   (c.base+320,[.read (c.a.input+8) 8]),
   (c.base+324,[])]

def dataLengthEvents (c : Call) : List Observation :=
  [(c.base+336,[.read (c.a.input+16) 8])]

def dropIndexEvents (c : Call) : List Observation :=
  [(c.base+348,[]),
   (c.base+352,[.write (c.a.connection+1464) 8])]

def finValueEvents (c : Call) : List Observation :=
  [(c.base+368,[])]

def rstValueEvents (c : Call) : List Observation :=
  [(c.base+376,[])]

def setSignalEvents (c : Call) : List Observation :=
  [(c.base+380,[.write (c.a.connection+1480) 8])]

def signalLengthEvents (c : Call) : List Observation :=
  [(c.base+384,[.read (c.a.input+16) 8])]

def finishArgsEvents (c : Call) : List Observation :=
  [(c.base+732,[]),
   (c.base+736,[.read (c.frame+24) 8])]

def failureArgsEvents (c : Call) : List Observation :=
  [(c.base+748,[.read (c.frame+16) 8]),
   (c.base+752,[.read (c.frame+56) 8]),
   (c.base+756,[.read (c.frame+24) 8]),
   (c.base+760,[.read (c.frame+32) 8])]

def selectStreamEvents (c : Call) : List Observation :=
  [(c.base+396,[.read (c.frame+88) 8]),
   (c.base+400,[.write (c.frame+64) 8]),
   (c.base+404,[]),
   (c.base+408,[.read (c.frame+48) 8]),
   (c.base+412,[.write (c.frame+240) 8]),
   (c.base+416,[]),
   (c.base+420,[.write (c.frame+248) 8])]

def setHandleEvents (c : Call) : List Observation :=
  [(c.base+424,[.read (c.a.row) 8]),
   (c.base+428,[]),
   (c.base+432,[]),
   (c.base+436,[.write (c.frame+224) 8]),
   (c.base+440,[]),
   (c.base+444,[.write (c.frame+232) 8]),
   (c.base+448,[.read (c.a.connection+1480) 8])]

def setReleaseEvents (c : Call) : List Observation :=
  [(c.base+460,[.write (c.frame+88) 8]),
   (c.base+464,[]),
   (c.base+468,[.read (c.a.row+312) 8]),
   (c.base+472,[.write (c.frame+72) 8]),
   (c.base+476,[.read (c.a.row+288) 8]),
   (c.base+480,[.write (c.frame+80) 8])]

def copyConnEvents (c : Call) : List Observation :=
  [(c.base+484,[.read (c.frame+48) 8]),
   (c.base+488,[.write (c.frame+96) 8]),
   (c.base+492,[]),
   (c.base+496,[.write (c.frame+104) 8]),
   (c.base+500,[.read (c.a.connection+1528) 8]),
   (c.base+504,[.write (c.frame+176) 8]),
   (c.base+508,[.read (c.a.connection+1544) 8]),
   (c.base+512,[.write (c.frame+184) 8])]

def copyStreamEvents (c : Call) : List Observation :=
  [(c.base+516,[.read (c.a.row+24) 8]),
   (c.base+520,[.write (c.frame+128) 8]),
   (c.base+524,[.read (c.a.row+96) 8]),
   (c.base+528,[.write (c.frame+136) 8]),
   (c.base+532,[.read (c.a.row+104) 8]),
   (c.base+536,[.write (c.frame+144) 8]),
   (c.base+540,[.read (c.a.row) 8]),
   (c.base+544,[]),
   (c.base+548,[]),
   (c.base+552,[.write (c.frame+152) 8]),
   (c.base+556,[]),
   (c.base+560,[.write (c.frame+192) 8])]

def loadPrevEvents (c : Call) : List Observation :=
  [(c.base+564,[.read (c.a.row+120) 8]),
   (c.base+568,[.write (c.frame+168) 8]),
   (c.base+572,[.read (c.a.state+1312) 8])]

def linkPrevEvents (c : Call) : List Observation :=
  [(c.base+584,[]),
   (c.base+588,[]),
   (c.base+592,[]),
   (c.base+596,[]),
   (c.base+600,[.write (c.frame+104) 8])]

def loadNextEvents (c : Call) : List Observation :=
  [(c.base+604,[.read (c.a.row+112) 8]),
   (c.base+608,[.write (c.frame+160) 8]),
   (c.base+612,[]),
   (c.base+616,[.write (c.frame+112) 8])]

def linkNextEvents (c : Call) : List Observation :=
  [(c.base+628,[]),
   (c.base+632,[]),
   (c.base+636,[]),
   (c.base+640,[]),
   (c.base+644,[.write (c.frame+112) 8])]

def getKindEvents (c : Call) : List Observation :=
  [(c.base+648,[]),
   (c.base+652,[.write (c.frame+120) 8]),
   (c.base+656,[.read (c.a.row+32) 8]),
   (c.base+660,[])]

def getPeerEvents (c : Call) : List Observation :=
  [(c.base+672,[.read (c.a.row+56) 8])]

def locatePeerEvents (c : Call) : List Observation :=
  [(c.base+684,[]),
   (c.base+688,[]),
   (c.base+692,[.read (c.a.state+1328) 8]),
   (c.base+696,[]),
   (c.base+700,[.write (c.frame+120) 8]),
   (c.base+704,[])]

def copyPeerEvents (c : Call) : List Observation :=
  [(c.base+708,[.read (c.a.gossip+80) 8]),
   (c.base+712,[.write (c.frame+200) 8]),
   (c.base+716,[.read (c.a.gossip+88) 8]),
   (c.base+720,[.write (c.frame+208) 8]),
   (c.base+724,[.read (c.a.gossip+72) 8]),
   (c.base+728,[.write (c.frame+216) 8])]

def tooLongEvents (c : Call) : List Observation :=
  [(c.base+48,[]),
   (c.base+52,[])]

def badIDEvents (c : Call) : List Observation :=
  [(c.base+64,[]),
   (c.base+68,[])]

def reservedEvents (c : Call) : List Observation :=
  [(c.base+80,[]),
   (c.base+84,[])]

def existingEvents (c : Call) : List Observation :=
  [(c.base+168,[]),
   (c.base+172,[])]

def duplicateEvents (c : Call) : List Observation :=
  [(c.base+176,[]),
   (c.base+180,[])]

def createdEvents (c : Call) : List Observation :=
  [(c.base+212,[]),
   (c.base+216,[])]

def afterResetEvents (c : Call) : List Observation :=
  [(c.base+268,[])]

def missingEvents (c : Call) : List Observation :=
  [(c.base+272,[]),
   (c.base+276,[])]

def signaledEvents (c : Call) : List Observation :=
  [(c.base+328,[]),
   (c.base+332,[])]

def hasDataEvents (c : Call) : List Observation :=
  [(c.base+340,[]),
   (c.base+344,[])]

def afterDataEvents (c : Call) : List Observation :=
  [(c.base+356,[])]

def isResetEvents (c : Call) : List Observation :=
  [(c.base+360,[]),
   (c.base+364,[])]

def afterFinEvents (c : Call) : List Observation :=
  [(c.base+372,[])]

def deferSignalEvents (c : Call) : List Observation :=
  [(c.base+388,[]),
   (c.base+392,[])]

def skipReleaseEvents (c : Call) : List Observation :=
  [(c.base+452,[]),
   (c.base+456,[])]

def noPrevEvents (c : Call) : List Observation :=
  [(c.base+576,[]),
   (c.base+580,[])]

def noNextEvents (c : Call) : List Observation :=
  [(c.base+620,[]),
   (c.base+624,[])]

def otherKindEvents (c : Call) : List Observation :=
  [(c.base+664,[]),
   (c.base+668,[])]

def noPeerEvents (c : Call) : List Observation :=
  [(c.base+676,[]),
   (c.base+680,[])]

def afterFinishEvents (c : Call) : List Observation :=
  [(c.base+744,[])]


end Libp2p.MplexFrame.ARM64
