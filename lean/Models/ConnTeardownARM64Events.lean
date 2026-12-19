import Models.ConnTeardownARM64Entry

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def leadEvents (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.write (c.frame+16) 8]),
   (c.base+12,[.write (c.frame+24) 8]),
   (c.base+16,[.read (c.a.now) 8]),
   (c.base+20,[.write (c.frame+32) 8]),
   (c.base+24,[.read (c.a.input) 8]),
   (c.base+28,[.write (c.frame+40) 8]),
   (c.base+32,[.read (c.a.input+8) 8]),
   (c.base+36,[.write (c.frame+48) 8])]

def readHeadEvents (c : Call) : List Observation :=
  [(c.base+40,[.read (c.frame+16) 8]),
   (c.base+44,[.read (c.frame+48) 8]),
   (c.base+48,[]),
   (c.base+52,[.read (c.a.connection+1520) 8])]

def tablesEvents (c : Call) : List Observation :=
  [(c.base+64,[.write (c.frame+88) 8]),
   (c.base+68,[.read (c.a.state+1312) 8]),
   (c.base+72,[]),
   (c.base+76,[])]

def streamOffsetEvents (c : Call) : List Observation :=
  [(c.base+80,[])]

def streamPointerEvents (c : Call) : List Observation :=
  [(c.base+84,[.write (c.frame+64) 8]),
   (c.base+88,[])]

def followingEvents (c : Call) : List Observation :=
  [(c.base+240,[]),
   (c.base+244,[]),
   (c.base+248,[]),
   (c.base+252,[]),
   (c.base+256,[.write (c.frame+112) 8])]

def allocationsEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [(c.base+92,[.read (c.a.stream r+312) 8]),
   (c.base+96,[.write (c.frame+72) 8]),
   (c.base+100,[.read (c.a.stream r+288) 8]),
   (c.base+104,[.write (c.frame+80) 8])]

def ownerEvents (c : Call) : List Observation :=
  [(c.base+108,[.read (c.frame+48) 8]),
   (c.base+112,[.write (c.frame+96) 8]),
   (c.base+116,[]),
   (c.base+120,[.write (c.frame+104) 8])]

def countsEvents (c : Call) : List Observation :=
  [(c.base+124,[.read (c.a.connection+1528) 8]),
   (c.base+128,[.write (c.frame+176) 8]),
   (c.base+132,[.read (c.a.connection+1544) 8]),
   (c.base+136,[.write (c.frame+184) 8])]

def metadataEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [(c.base+140,[.read (c.a.connection+1464) 8]),
   (c.base+144,[.write (c.frame+192) 8]),
   (c.base+148,[.read (c.a.stream r+24) 8]),
   (c.base+152,[.write (c.frame+128) 8])]

def queueEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [(c.base+156,[.read (c.a.stream r+96) 8]),
   (c.base+160,[.write (c.frame+136) 8]),
   (c.base+164,[.read (c.a.stream r+104) 8]),
   (c.base+168,[.write (c.frame+144) 8])]

def generationEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [(c.base+172,[.read (c.a.stream r) 8]),
   (c.base+176,[]),
   (c.base+180,[.read (c.frame+88) 8]),
   (c.base+184,[])]

def stampEvents (c : Call) : List Observation :=
  [(c.base+188,[.write (c.frame+224) 8]),
   (c.base+192,[]),
   (c.base+196,[.write (c.frame+152) 8]),
   (c.base+200,[]),
   (c.base+204,[.write (c.frame+232) 8])]

def linksEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [(c.base+208,[]),
   (c.base+212,[.write (c.frame+168) 8]),
   (c.base+216,[.read (c.a.stream r+112) 8]),
   (c.base+220,[.write (c.frame+160) 8]),
   (c.base+224,[]),
   (c.base+228,[.write (c.frame+112) 8])]

def readKindEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [(c.base+260,[]),
   (c.base+264,[.write (c.frame+120) 8]),
   (c.base+268,[.read (c.a.stream r+32) 8]),
   (c.base+272,[])]

def readPeerEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [(c.base+284,[.read (c.a.stream r+56) 8])]

def outgoingEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [(c.base+320,[.read (c.a.row r+80) 8]),
   (c.base+324,[.write (c.frame+200) 8]),
   (c.base+328,[.read (c.a.row r+88) 8]),
   (c.base+332,[.write (c.frame+208) 8])]

def readyEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [(c.base+336,[.read (c.a.row r+72) 8]),
   (c.base+340,[.write (c.frame+216) 8])]

def killArgsEvents (c : Call) : List Observation :=
  [(c.base+344,[]),
   (c.base+348,[.read (c.frame+24) 8])]

def peerValueEvents (c : Call) : List Observation :=
  [(c.base+360,[.read (c.a.connection+16) 8])]

def detachEvents (c : Call) : List Observation :=
  [(c.base+372,[]),
   (c.base+376,[.write (c.a.connection+16) 8])]

def queryEvents (c : Call) : List Observation :=
  [(c.base+380,[.write (c.frame+64) 8]),
   (c.base+384,[.read (c.frame+48) 8]),
   (c.base+388,[.write (c.frame+72) 8])]

def seekArgsEvents (c : Call) : List Observation :=
  [(c.base+444,[]),
   (c.base+448,[])]

def answerEvents (c : Call) : List Observation :=
  [(c.base+456,[.read (c.frame+80) 8])]

def readFlagsEvents (c : Call) : List Observation :=
  [(c.base+660,[.read (c.a.connection+8) 8]),
   (c.base+664,[]),
   (c.base+668,[])]

def reportedEvents (c : Call) : List Observation :=
  [(c.base+680,[]),
   (c.base+684,[])]

def markEvents (c : Call) : List Observation :=
  [(c.base+696,[]),
   (c.base+700,[.write (c.a.connection+8) 8])]

def sizeArgEvents (c : Call) : List Observation :=
  [(c.base+704,[]),
   (c.base+708,[.write (c.frame+64) 8]),
   (c.base+712,[]),
   (c.base+716,[.write (c.frame+72) 8])]

def reserveArgsEvents (c : Call) : List Observation :=
  [(c.base+720,[.read (c.frame+24) 8]),
   (c.base+724,[])]

def releaseAddressEvents (c : Call) : List Observation :=
  [(c.base+792,[.read (c.frame+16) 8]),
   (c.base+796,[.read (c.frame+48) 8]),
   (c.base+800,[]),
   (c.base+804,[.read (c.a.connection+128) 8])]

def releaseArgsEvents (c : Call) : List Observation :=
  [(c.base+808,[.write (c.frame+64) 8]),
   (c.base+812,[])]

def restoreAddressEvents (c : Call) : List Observation :=
  [(c.base+820,[.read (c.frame+16) 8]),
   (c.base+824,[.read (c.frame+48) 8]),
   (c.base+828,[]),
   (c.base+832,[])]

def clearParserEvents (c : Call) : List Observation :=
  [(c.base+836,[.write (c.a.connection+128) 8]),
   (c.base+840,[.write (c.a.connection+136) 8]),
   (c.base+844,[.write (c.a.connection+152) 8]),
   (c.base+848,[.write (c.a.connection+1624) 8])]

def departureEvents (c : Call) : List Observation :=
  [(c.base+580,[.read (c.frame+16) 8]),
   (c.base+584,[.read (c.frame+32) 8]),
   (c.base+588,[.write (c.frame+72) 8]),
   (c.base+592,[.read (c.a.state+1352) 8]),
   (c.base+596,[.write (c.frame+80) 8])]

def departArgsEvents (c : Call) : List Observation :=
  [(c.base+644,[]),
   (c.base+648,[.read (c.frame+24) 8])]

def timeTagEvents (c : Call) : List Observation :=
  [(c.base+764,[.read (c.frame+16) 8]),
   (c.base+768,[.read (c.frame+48) 8]),
   (c.base+772,[]),
   (c.base+776,[.read (c.a.connection+24) 8])]

def reasonArgEvents (c : Call) : List Observation :=
  [(c.base+780,[.write (c.a.record+16) 8])]

def reasonValueEvents (c : Call) : List Observation :=
  [(c.base+784,[.read (c.frame+40) 8]),
   (c.base+788,[.write (c.a.record+24) 8])]

def peerOffsetOfEvents (c : Call) : List Observation :=
  [(c.base+296,[]),
   (c.base+300,[]),
   (c.base+304,[.read (c.a.state+1328) 8]),
   (c.base+308,[])]

def rowPointerEvents (c : Call) : List Observation :=
  [(c.base+312,[.write (c.frame+120) 8]),
   (c.base+316,[])]

def recordOffsetEvents (c : Call) : List Observation :=
  [(c.base+392,[]),
   (c.base+396,[]),
   (c.base+400,[.read (c.a.state+1328) 8]),
   (c.base+404,[])]

def peerPointerEvents (c : Call) : List Observation :=
  [(c.base+408,[])]

def rememberPeerEvents (c : Call) : List Observation :=
  [(c.base+412,[.write (c.frame+56) 8]),
   (c.base+416,[.read (c.a.peer+8) 8])]

def primaryOffsetEvents (c : Call) : List Observation :=
  [(c.base+420,[]),
   (c.base+424,[]),
   (c.base+428,[.read (c.a.state+1296) 8]),
   (c.base+432,[])]

def replacementEvents (c : Call) : List Observation :=
  [(c.base+468,[.read (c.frame+16) 8]),
   (c.base+472,[.read (c.frame+56) 8]),
   (c.base+476,[.read (c.a.state+1296) 8]),
   (c.base+480,[]),
   (c.base+484,[])]

def commitIndexEvents (c : Call) : List Observation :=
  [(c.base+512,[.write (c.a.peer+8) 8]),
   (c.base+516,[])]

def directionBitsEvents (c : Call) : List Observation :=
  [(c.base+520,[.read (c.a.other+8) 8]),
   (c.base+524,[]),
   (c.base+528,[.read (c.a.peer+72) 8]),
   (c.base+532,[]),
   (c.base+536,[])]

def commitFlagsEvents (c : Call) : List Observation :=
  [(c.base+540,[.write (c.a.peer+72) 8])]

def addressLoEvents (c : Call) : List Observation :=
  [(c.base+544,[.read (c.a.other+48) 8]),
   (c.base+548,[.write (c.a.peer+96) 8])]

def addressHiEvents (c : Call) : List Observation :=
  [(c.base+552,[.read (c.a.other+56) 8]),
   (c.base+556,[.write (c.a.peer+104) 8])]

def addressFamilyEvents (c : Call) : List Observation :=
  [(c.base+560,[.read (c.a.other+32) 8]),
   (c.base+564,[.write (c.a.peer+112) 8])]

def restartArgsEvents (c : Call) : List Observation :=
  [(c.base+568,[])]

def columnEvents (c : Call) : List Observation :=
  [(c.base+600,[.read (c.frame+64) 8]),
   (c.base+604,[]),
   (c.base+608,[]),
   (c.base+612,[.read (c.a.state+1360) 8]),
   (c.base+616,[])]

def downFieldsEvents (c : Call) : List Observation :=
  [(c.base+620,[.write (c.frame+88) 8]),
   (c.base+624,[.read (c.a.state+1344) 8]),
   (c.base+628,[.write (c.frame+96) 8])]

def peerFieldEvents (c : Call) : List Observation :=
  [(c.base+632,[.read (c.frame+56) 8]),
   (c.base+636,[]),
   (c.base+640,[.write (c.frame+104) 8])]

def actionCursorEvents (c : Call) : List Observation :=
  [(c.base+740,[.read (c.frame+24) 8]),
   (c.base+744,[.read (c.a.actions+8) 8]),
   (c.base+748,[.read (c.a.actions+16) 8]),
   (c.base+752,[])]

def actionBodyEvents (c : Call) : List Observation :=
  [(c.base+756,[]),
   (c.base+760,[])]

def scaleConstantEvents (c : Call) : List Observation :=
  [(c.base+488,[]),
   (c.base+492,[]),
   (c.base+496,[])]

def scaleIndexEvents (c : Call) : List Observation :=
  [(c.base+500,[]),
   (c.base+504,[]),
   (c.base+508,[])]

def emptyEvents (c : Call) : List Observation :=
  [(c.base+56,[]),
   (c.base+60,[])]

def lastLinkEvents (c : Call) : List Observation :=
  [(c.base+232,[]),
   (c.base+236,[])]

def skipKindEvents (c : Call) : List Observation :=
  [(c.base+276,[]),
   (c.base+280,[])]

def missingEvents (c : Call) : List Observation :=
  [(c.base+288,[]),
   (c.base+292,[])]

def againEvents (c : Call) : List Observation :=
  [(c.base+356,[])]

def unboundEvents (c : Call) : List Observation :=
  [(c.base+364,[]),
   (c.base+368,[])]

def secondaryEvents (c : Call) : List Observation :=
  [(c.base+436,[]),
   (c.base+440,[])]

def noOtherEvents (c : Call) : List Observation :=
  [(c.base+460,[]),
   (c.base+464,[])]

def inboundEvents (c : Call) : List Observation :=
  [(c.base+672,[]),
   (c.base+676,[])]

def alreadyEvents (c : Call) : List Observation :=
  [(c.base+688,[]),
   (c.base+692,[])]

def fullEvents (c : Call) : List Observation :=
  [(c.base+732,[]),
   (c.base+736,[])]

def afterUpEvents (c : Call) : List Observation :=
  [(c.base+576,[])]

def afterDownEvents (c : Call) : List Observation :=
  [(c.base+656,[])]


end Libp2p.ConnTeardown.ARM64
