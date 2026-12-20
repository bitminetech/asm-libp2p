import Models.YamuxFrameARM64Entry

namespace Libp2p.YamuxFrame.ARM64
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

def versionByteEvents (c : Call) : List Observation :=
  [(c.base+24,[.read (c.a.input) 8]),
   (c.base+28,[.write (c.frame+48) 8]),
   (c.base+32,[]),
   (c.base+36,[.read (c.a.connection+1432) 8]),
   (c.base+40,[]),
   (c.base+44,[])]

def typeFlagsEvents (c : Call) : List Observation :=
  [(c.base+56,[]),
   (c.base+60,[]),
   (c.base+64,[]),
   (c.base+68,[.write (c.frame+104) 8]),
   (c.base+72,[]),
   (c.base+76,[]),
   (c.base+80,[]),
   (c.base+84,[]),
   (c.base+88,[]),
   (c.base+92,[]),
   (c.base+96,[]),
   (c.base+100,[]),
   (c.base+104,[.write (c.frame+112) 8])]

def streamIDEvents (c : Call) : List Observation :=
  [(c.base+108,[]),
   (c.base+112,[]),
   (c.base+116,[]),
   (c.base+120,[]),
   (c.base+124,[]),
   (c.base+128,[]),
   (c.base+132,[]),
   (c.base+136,[]),
   (c.base+140,[]),
   (c.base+144,[]),
   (c.base+148,[]),
   (c.base+152,[]),
   (c.base+156,[]),
   (c.base+160,[]),
   (c.base+164,[]),
   (c.base+168,[]),
   (c.base+172,[]),
   (c.base+176,[.write (c.frame+72) 8])]

def sizeBytesEvents (c : Call) : List Observation :=
  [(c.base+180,[.read (c.a.connection+1440) 8]),
   (c.base+184,[]),
   (c.base+188,[]),
   (c.base+192,[]),
   (c.base+196,[]),
   (c.base+200,[]),
   (c.base+204,[]),
   (c.base+208,[]),
   (c.base+212,[]),
   (c.base+216,[]),
   (c.base+220,[]),
   (c.base+224,[]),
   (c.base+228,[]),
   (c.base+232,[]),
   (c.base+236,[]),
   (c.base+240,[]),
   (c.base+244,[]),
   (c.base+248,[]),
   (c.base+252,[.write (c.frame+40) 8]),
   (c.base+256,[.read (c.frame+104) 8])]

def fetchIDEvents (c : Call) : List Observation :=
  [(c.base+276,[.read (c.frame+72) 8])]

def chooseArgsEvents (c : Call) : List Observation :=
  [(c.base+288,[.read (c.frame+48) 8]),
   (c.base+292,[.write (c.frame+64) 8]),
   (c.base+296,[.read (c.frame+112) 8]),
   (c.base+300,[]),
   (c.base+304,[]),
   (c.base+308,[]),
   (c.base+312,[.write (c.frame+80) 8]),
   (c.base+316,[]),
   (c.base+320,[])]

def testSynEvents (c : Call) : List Observation :=
  [(c.base+856,[.read (c.frame+112) 8]),
   (c.base+860,[])]

def getCountEvents (c : Call) : List Observation :=
  [(c.base+872,[.read (c.a.connection+1496) 8])]

def ping0Events (c : Call) : List Observation :=
  [(c.base+900,[.read (c.a.connection+1504) 8]),
   (c.base+904,[]),
   (c.base+908,[]),
   (c.base+912,[]),
   (c.base+916,[.write (c.a.connection+1504) 8])]

def ping1Events (c : Call) : List Observation :=
  [(c.base+924,[.read (c.a.connection+1504) 8]),
   (c.base+928,[]),
   (c.base+932,[]),
   (c.base+936,[]),
   (c.base+940,[]),
   (c.base+944,[.write (c.a.connection+1504) 8])]

def ping2Events (c : Call) : List Observation :=
  [(c.base+960,[.read (c.a.connection+1512) 8]),
   (c.base+964,[]),
   (c.base+968,[]),
   (c.base+972,[]),
   (c.base+976,[.write (c.a.connection+1512) 8])]

def ping3Events (c : Call) : List Observation :=
  [(c.base+984,[.read (c.a.connection+1512) 8]),
   (c.base+988,[]),
   (c.base+992,[]),
   (c.base+996,[]),
   (c.base+1000,[]),
   (c.base+1004,[.write (c.a.connection+1512) 8])]

def bumpCountEvents (c : Call) : List Observation :=
  [(c.base+1008,[]),
   (c.base+1012,[.write (c.a.connection+1496) 8])]

def getMatchEvents (c : Call) : List Observation :=
  [(c.base+328,[.read (c.frame+88) 8])]

def setFlagsEvents (c : Call) : List Observation :=
  [(c.base+340,[.read (c.frame+16) 8]),
   (c.base+344,[.read (c.frame+48) 8]),
   (c.base+348,[]),
   (c.base+352,[.read (c.frame+112) 8]),
   (c.base+356,[.write (c.a.connection+1480) 8])]

def indexArgsEvents (c : Call) : List Observation :=
  [(c.base+368,[]),
   (c.base+372,[])]

def setIndexEvents (c : Call) : List Observation :=
  [(c.base+380,[.read (c.frame+16) 8]),
   (c.base+384,[.read (c.frame+48) 8]),
   (c.base+388,[]),
   (c.base+392,[.read (c.frame+96) 8]),
   (c.base+396,[.write (c.a.connection+1464) 8])]

def getSlotEvents (c : Call) : List Observation :=
  [(c.base+400,[.read (c.frame+88) 8]),
   (c.base+404,[]),
   (c.base+408,[.read (c.frame+40) 8]),
   (c.base+412,[.read (c.frame+104) 8])]

def getWindowEvents (c : Call) : List Observation :=
  [(c.base+424,[.read (c.a.row+72) 8])]

def setLengthEvents (c : Call) : List Observation :=
  [(c.base+440,[.write (c.a.connection+1472) 8])]

def addCreditEvents (c : Call) : List Observation :=
  [(c.base+456,[.read (c.a.row+64) 8]),
   (c.base+460,[]),
   (c.base+464,[.write (c.a.row+64) 8])]

def finishArgsEvents (c : Call) : List Observation :=
  [(c.base+808,[]),
   (c.base+812,[.read (c.frame+24) 8])]

def failureArgsEvents (c : Call) : List Observation :=
  [(c.base+1020,[.read (c.frame+16) 8]),
   (c.base+1024,[.read (c.frame+56) 8]),
   (c.base+1028,[.read (c.frame+24) 8]),
   (c.base+1032,[.read (c.frame+32) 8])]

def dropIndexEvents (c : Call) : List Observation :=
  [(c.base+824,[]),
   (c.base+828,[.write (c.a.connection+1464) 8])]

def getTypeEvents (c : Call) : List Observation :=
  [(c.base+832,[.read (c.frame+104) 8])]

def dropLengthEvents (c : Call) : List Observation :=
  [(c.base+844,[.read (c.frame+40) 8]),
   (c.base+848,[.write (c.a.connection+1472) 8])]

def selectStreamEvents (c : Call) : List Observation :=
  [(c.base+468,[.read (c.frame+88) 8]),
   (c.base+472,[.write (c.frame+64) 8]),
   (c.base+476,[]),
   (c.base+480,[.read (c.frame+48) 8]),
   (c.base+484,[.write (c.frame+240) 8]),
   (c.base+488,[]),
   (c.base+492,[.write (c.frame+248) 8])]

def setHandleEvents (c : Call) : List Observation :=
  [(c.base+496,[.read (c.a.row) 8]),
   (c.base+500,[]),
   (c.base+504,[]),
   (c.base+508,[.write (c.frame+224) 8]),
   (c.base+512,[]),
   (c.base+516,[.write (c.frame+232) 8]),
   (c.base+520,[.read (c.a.connection+1480) 8]),
   (c.base+524,[])]

def setReleaseEvents (c : Call) : List Observation :=
  [(c.base+536,[.write (c.frame+88) 8]),
   (c.base+540,[]),
   (c.base+544,[.read (c.a.row+312) 8]),
   (c.base+548,[.write (c.frame+72) 8]),
   (c.base+552,[.read (c.a.row+288) 8]),
   (c.base+556,[.write (c.frame+80) 8])]

def copyConnEvents (c : Call) : List Observation :=
  [(c.base+560,[.read (c.frame+48) 8]),
   (c.base+564,[.write (c.frame+96) 8]),
   (c.base+568,[]),
   (c.base+572,[.write (c.frame+104) 8]),
   (c.base+576,[.read (c.a.connection+1528) 8]),
   (c.base+580,[.write (c.frame+176) 8]),
   (c.base+584,[.read (c.a.connection+1544) 8]),
   (c.base+588,[.write (c.frame+184) 8])]

def copyStreamEvents (c : Call) : List Observation :=
  [(c.base+592,[.read (c.a.row+24) 8]),
   (c.base+596,[.write (c.frame+128) 8]),
   (c.base+600,[.read (c.a.row+96) 8]),
   (c.base+604,[.write (c.frame+136) 8]),
   (c.base+608,[.read (c.a.row+104) 8]),
   (c.base+612,[.write (c.frame+144) 8]),
   (c.base+616,[.read (c.a.row) 8]),
   (c.base+620,[]),
   (c.base+624,[]),
   (c.base+628,[.write (c.frame+152) 8]),
   (c.base+632,[]),
   (c.base+636,[.write (c.frame+192) 8])]

def loadPrevEvents (c : Call) : List Observation :=
  [(c.base+640,[.read (c.a.row+120) 8]),
   (c.base+644,[.write (c.frame+168) 8]),
   (c.base+648,[.read (c.a.state+1312) 8])]

def linkPrevEvents (c : Call) : List Observation :=
  [(c.base+660,[]),
   (c.base+664,[]),
   (c.base+668,[]),
   (c.base+672,[]),
   (c.base+676,[.write (c.frame+104) 8])]

def loadNextEvents (c : Call) : List Observation :=
  [(c.base+680,[.read (c.a.row+112) 8]),
   (c.base+684,[.write (c.frame+160) 8]),
   (c.base+688,[]),
   (c.base+692,[.write (c.frame+112) 8])]

def linkNextEvents (c : Call) : List Observation :=
  [(c.base+704,[]),
   (c.base+708,[]),
   (c.base+712,[]),
   (c.base+716,[]),
   (c.base+720,[.write (c.frame+112) 8])]

def getKindEvents (c : Call) : List Observation :=
  [(c.base+724,[]),
   (c.base+728,[.write (c.frame+120) 8]),
   (c.base+732,[.read (c.a.row+32) 8]),
   (c.base+736,[])]

def getPeerEvents (c : Call) : List Observation :=
  [(c.base+748,[.read (c.a.row+56) 8])]

def locatePeerEvents (c : Call) : List Observation :=
  [(c.base+760,[]),
   (c.base+764,[]),
   (c.base+768,[.read (c.a.state+1328) 8]),
   (c.base+772,[]),
   (c.base+776,[.write (c.frame+120) 8]),
   (c.base+780,[])]

def copyPeerEvents (c : Call) : List Observation :=
  [(c.base+784,[.read (c.a.gossip+80) 8]),
   (c.base+788,[.write (c.frame+200) 8]),
   (c.base+792,[.read (c.a.gossip+88) 8]),
   (c.base+796,[.write (c.frame+208) 8]),
   (c.base+800,[.read (c.a.gossip+72) 8]),
   (c.base+804,[.write (c.frame+216) 8])]

def badVersionEvents (c : Call) : List Observation :=
  [(c.base+48,[]),
   (c.base+52,[])]

def isPingEvents (c : Call) : List Observation :=
  [(c.base+260,[]),
   (c.base+264,[])]

def badTypeEvents (c : Call) : List Observation :=
  [(c.base+268,[]),
   (c.base+272,[])]

def zeroIDEvents (c : Call) : List Observation :=
  [(c.base+280,[]),
   (c.base+284,[])]

def rejectedEvents (c : Call) : List Observation :=
  [(c.base+332,[]),
   (c.base+336,[])]

def absentEvents (c : Call) : List Observation :=
  [(c.base+360,[]),
   (c.base+364,[])]

def windowEvents (c : Call) : List Observation :=
  [(c.base+416,[]),
   (c.base+420,[])]

def enoughEvents (c : Call) : List Observation :=
  [(c.base+428,[]),
   (c.base+432,[])]

def overflowEvents (c : Call) : List Observation :=
  [(c.base+436,[])]

def hasDataEvents (c : Call) : List Observation :=
  [(c.base+444,[]),
   (c.base+448,[])]

def afterDataEvents (c : Call) : List Observation :=
  [(c.base+452,[])]

def skipReleaseEvents (c : Call) : List Observation :=
  [(c.base+528,[]),
   (c.base+532,[])]

def noPrevEvents (c : Call) : List Observation :=
  [(c.base+652,[]),
   (c.base+656,[])]

def noNextEvents (c : Call) : List Observation :=
  [(c.base+696,[]),
   (c.base+700,[])]

def otherKindEvents (c : Call) : List Observation :=
  [(c.base+740,[]),
   (c.base+744,[])]

def noPeerEvents (c : Call) : List Observation :=
  [(c.base+752,[]),
   (c.base+756,[])]

def afterFinishEvents (c : Call) : List Observation :=
  [(c.base+820,[])]

def noLengthEvents (c : Call) : List Observation :=
  [(c.base+836,[]),
   (c.base+840,[])]

def afterAbsentEvents (c : Call) : List Observation :=
  [(c.base+852,[])]

def noSynEvents (c : Call) : List Observation :=
  [(c.base+864,[]),
   (c.base+868,[])]

def fullEvents (c : Call) : List Observation :=
  [(c.base+876,[]),
   (c.base+880,[])]

def upperEvents (c : Call) : List Observation :=
  [(c.base+884,[]),
   (c.base+888,[])]

def oddFirstEvents (c : Call) : List Observation :=
  [(c.base+892,[]),
   (c.base+896,[])]

def firstQueuedEvents (c : Call) : List Observation :=
  [(c.base+920,[])]

def secondQueuedEvents (c : Call) : List Observation :=
  [(c.base+948,[])]

def oddLastEvents (c : Call) : List Observation :=
  [(c.base+952,[]),
   (c.base+956,[])]

def thirdQueuedEvents (c : Call) : List Observation :=
  [(c.base+980,[])]

def afterPingEvents (c : Call) : List Observation :=
  [(c.base+1016,[])]


end Libp2p.YamuxFrame.ARM64
