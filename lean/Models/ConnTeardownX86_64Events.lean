import Models.ConnTeardownX86_64Entry

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,7,none,none⟩,
   ⟨c.base+7,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+12,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+17,3,some ((c.a.now),8),none⟩,
   ⟨c.base+20,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+25,3,some ((c.a.input),8),none⟩,
   ⟨c.base+28,5,none,some ((c.frame+40),8)⟩,
   ⟨c.base+33,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+37,5,none,some ((c.frame+48),8)⟩]

def readHeadEvents (c : Call) : List Observation :=
  [⟨c.base+42,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+47,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+52,3,none,none⟩,
   ⟨c.base+55,7,some ((c.a.connection+1520),8),none⟩]

def tablesEvents (c : Call) : List Observation :=
  [⟨c.base+72,5,none,some ((c.frame+88),8)⟩,
   ⟨c.base+77,7,some ((c.a.state+1312),8),none⟩,
   ⟨c.base+84,7,none,none⟩,
   ⟨c.base+91,4,none,none⟩]

def streamOffsetEvents (c : Call) : List Observation :=
  [⟨c.base+95,3,none,none⟩]

def streamPointerEvents (c : Call) : List Observation :=
  [⟨c.base+98,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+103,3,none,none⟩]

def followingEvents (c : Call) : List Observation :=
  [⟨c.base+328,7,none,none⟩,
   ⟨c.base+335,4,none,none⟩,
   ⟨c.base+339,3,none,none⟩,
   ⟨c.base+342,4,none,none⟩,
   ⟨c.base+346,5,none,some ((c.frame+112),8)⟩]

def allocationsEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [⟨c.base+106,7,some ((c.a.stream r+312),8),none⟩,
   ⟨c.base+113,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+118,7,some ((c.a.stream r+288),8),none⟩,
   ⟨c.base+125,5,none,some ((c.frame+80),8)⟩]

def ownerEvents (c : Call) : List Observation :=
  [⟨c.base+130,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+135,5,none,some ((c.frame+96),8)⟩,
   ⟨c.base+140,7,none,none⟩,
   ⟨c.base+147,5,none,some ((c.frame+104),8)⟩]

def countsEvents (c : Call) : List Observation :=
  [⟨c.base+152,7,some ((c.a.connection+1528),8),none⟩,
   ⟨c.base+159,8,none,some ((c.frame+176),8)⟩,
   ⟨c.base+167,7,some ((c.a.connection+1544),8),none⟩,
   ⟨c.base+174,8,none,some ((c.frame+184),8)⟩]

def metadataEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [⟨c.base+182,7,some ((c.a.connection+1464),8),none⟩,
   ⟨c.base+189,8,none,some ((c.frame+192),8)⟩,
   ⟨c.base+197,4,some ((c.a.stream r+24),8),none⟩,
   ⟨c.base+201,8,none,some ((c.frame+128),8)⟩]

def queueEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [⟨c.base+209,4,some ((c.a.stream r+96),8),none⟩,
   ⟨c.base+213,8,none,some ((c.frame+136),8)⟩,
   ⟨c.base+221,4,some ((c.a.stream r+104),8),none⟩,
   ⟨c.base+225,8,none,some ((c.frame+144),8)⟩]

def generationEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [⟨c.base+233,3,some ((c.a.stream r),8),none⟩,
   ⟨c.base+236,4,none,none⟩,
   ⟨c.base+240,5,some ((c.frame+88),8),none⟩,
   ⟨c.base+245,3,none,none⟩]

def stampEvents (c : Call) : List Observation :=
  [⟨c.base+248,8,none,some ((c.frame+224),8)⟩,
   ⟨c.base+256,4,none,none⟩,
   ⟨c.base+260,8,none,some ((c.frame+152),8)⟩,
   ⟨c.base+268,7,none,none⟩,
   ⟨c.base+275,8,none,some ((c.frame+232),8)⟩]

def linksEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [⟨c.base+283,7,none,none⟩,
   ⟨c.base+290,8,none,some ((c.frame+168),8)⟩,
   ⟨c.base+298,4,some ((c.a.stream r+112),8),none⟩,
   ⟨c.base+302,8,none,some ((c.frame+160),8)⟩,
   ⟨c.base+310,7,none,none⟩,
   ⟨c.base+317,5,none,some ((c.frame+112),8)⟩]

def readKindEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [⟨c.base+351,7,none,none⟩,
   ⟨c.base+358,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+363,4,some ((c.a.stream r+32),8),none⟩,
   ⟨c.base+367,4,none,none⟩]

def readPeerEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [⟨c.base+377,4,some ((c.a.stream r+56),8),none⟩]

def outgoingEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [⟨c.base+416,4,some ((c.a.row r+80),8),none⟩,
   ⟨c.base+420,8,none,some ((c.frame+200),8)⟩,
   ⟨c.base+428,4,some ((c.a.row r+88),8),none⟩,
   ⟨c.base+432,8,none,some ((c.frame+208),8)⟩]

def readyEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [⟨c.base+440,4,some ((c.a.row r+72),8),none⟩,
   ⟨c.base+444,8,none,some ((c.frame+216),8)⟩]

def killArgsEvents (c : Call) : List Observation :=
  [⟨c.base+452,5,none,none⟩,
   ⟨c.base+457,5,some ((c.frame+24),8),none⟩]

def peerValueEvents (c : Call) : List Observation :=
  [⟨c.base+472,4,some ((c.a.connection+16),8),none⟩]

def detachEvents (c : Call) : List Observation :=
  [⟨c.base+486,7,none,none⟩,
   ⟨c.base+493,4,none,some ((c.a.connection+16),8)⟩]

def queryEvents (c : Call) : List Observation :=
  [⟨c.base+497,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+502,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+507,5,none,some ((c.frame+72),8)⟩]

def seekArgsEvents (c : Call) : List Observation :=
  [⟨c.base+575,5,none,none⟩,
   ⟨c.base+580,5,none,none⟩]

def answerEvents (c : Call) : List Observation :=
  [⟨c.base+590,5,some ((c.frame+80),8),none⟩]

def readFlagsEvents (c : Call) : List Observation :=
  [⟨c.base+815,4,some ((c.a.connection+8),8),none⟩,
   ⟨c.base+819,3,none,none⟩,
   ⟨c.base+822,4,none,none⟩]

def reportedEvents (c : Call) : List Observation :=
  [⟨c.base+832,3,none,none⟩,
   ⟨c.base+835,7,none,none⟩]

def markEvents (c : Call) : List Observation :=
  [⟨c.base+848,7,none,none⟩,
   ⟨c.base+855,4,none,some ((c.a.connection+8),8)⟩]

def sizeArgEvents (c : Call) : List Observation :=
  [⟨c.base+859,7,none,none⟩,
   ⟨c.base+866,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+871,7,none,none⟩,
   ⟨c.base+878,5,none,some ((c.frame+72),8)⟩]

def reserveArgsEvents (c : Call) : List Observation :=
  [⟨c.base+883,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+888,5,none,none⟩]

def releaseAddressEvents (c : Call) : List Observation :=
  [⟨c.base+957,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+962,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+967,3,none,none⟩,
   ⟨c.base+970,7,some ((c.a.connection+128),8),none⟩]

def releaseArgsEvents (c : Call) : List Observation :=
  [⟨c.base+977,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+982,5,none,none⟩]

def restoreAddressEvents (c : Call) : List Observation :=
  [⟨c.base+992,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+997,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+1002,3,none,none⟩,
   ⟨c.base+1005,7,none,none⟩]

def clearParserEvents (c : Call) : List Observation :=
  [⟨c.base+1012,7,none,some ((c.a.connection+128),8)⟩,
   ⟨c.base+1019,7,none,some ((c.a.connection+136),8)⟩,
   ⟨c.base+1026,7,none,some ((c.a.connection+152),8)⟩,
   ⟨c.base+1033,7,none,some ((c.a.connection+1624),8)⟩]

def departureEvents (c : Call) : List Observation :=
  [⟨c.base+715,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+720,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+725,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+730,7,some ((c.a.state+1352),8),none⟩,
   ⟨c.base+737,5,none,some ((c.frame+80),8)⟩]

def departArgsEvents (c : Call) : List Observation :=
  [⟨c.base+795,5,none,none⟩,
   ⟨c.base+800,5,some ((c.frame+24),8),none⟩]

def timeTagEvents (c : Call) : List Observation :=
  [⟨c.base+927,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+932,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+937,3,none,none⟩,
   ⟨c.base+940,4,some ((c.a.connection+24),8),none⟩]

def reasonArgEvents (c : Call) : List Observation :=
  [⟨c.base+944,4,none,some ((c.a.record+16),8)⟩]

def reasonValueEvents (c : Call) : List Observation :=
  [⟨c.base+948,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+953,4,none,some ((c.a.record+24),8)⟩]

def peerOffsetOfEvents (c : Call) : List Observation :=
  [⟨c.base+387,7,none,none⟩,
   ⟨c.base+394,4,none,none⟩,
   ⟨c.base+398,7,some ((c.a.state+1328),8),none⟩,
   ⟨c.base+405,3,none,none⟩]

def rowPointerEvents (c : Call) : List Observation :=
  [⟨c.base+408,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+413,3,none,none⟩]

def recordOffsetEvents (c : Call) : List Observation :=
  [⟨c.base+512,7,none,none⟩,
   ⟨c.base+519,4,none,none⟩,
   ⟨c.base+523,7,some ((c.a.state+1328),8),none⟩,
   ⟨c.base+530,3,none,none⟩]

def peerPointerEvents (c : Call) : List Observation :=
  [⟨c.base+533,3,none,none⟩]

def rememberPeerEvents (c : Call) : List Observation :=
  [⟨c.base+536,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+541,4,some ((c.a.peer+8),8),none⟩]

def primaryOffsetEvents (c : Call) : List Observation :=
  [⟨c.base+545,7,none,none⟩,
   ⟨c.base+552,4,none,none⟩,
   ⟨c.base+556,7,some ((c.a.state+1296),8),none⟩,
   ⟨c.base+563,3,none,none⟩]

def replacementEvents (c : Call) : List Observation :=
  [⟨c.base+601,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+606,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+611,7,some ((c.a.state+1296),8),none⟩,
   ⟨c.base+618,3,none,none⟩,
   ⟨c.base+621,3,none,none⟩]

def commitIndexEvents (c : Call) : List Observation :=
  [⟨c.base+646,4,none,some ((c.a.peer+8),8)⟩,
   ⟨c.base+650,3,none,none⟩]

def directionBitsEvents (c : Call) : List Observation :=
  [⟨c.base+653,4,some ((c.a.other+8),8),none⟩,
   ⟨c.base+657,4,none,none⟩,
   ⟨c.base+661,4,some ((c.a.peer+72),8),none⟩,
   ⟨c.base+665,4,none,none⟩,
   ⟨c.base+669,3,none,none⟩]

def commitFlagsEvents (c : Call) : List Observation :=
  [⟨c.base+672,4,none,some ((c.a.peer+72),8)⟩]

def addressLoEvents (c : Call) : List Observation :=
  [⟨c.base+676,4,some ((c.a.other+48),8),none⟩,
   ⟨c.base+680,4,none,some ((c.a.peer+96),8)⟩]

def addressHiEvents (c : Call) : List Observation :=
  [⟨c.base+684,4,some ((c.a.other+56),8),none⟩,
   ⟨c.base+688,4,none,some ((c.a.peer+104),8)⟩]

def addressFamilyEvents (c : Call) : List Observation :=
  [⟨c.base+692,4,some ((c.a.other+32),8),none⟩,
   ⟨c.base+696,4,none,some ((c.a.peer+112),8)⟩]

def restartArgsEvents (c : Call) : List Observation :=
  [⟨c.base+700,5,none,none⟩]

def columnEvents (c : Call) : List Observation :=
  [⟨c.base+742,5,some ((c.frame+64),8),none⟩,
   ⟨c.base+747,4,none,none⟩,
   ⟨c.base+751,4,none,none⟩,
   ⟨c.base+755,7,some ((c.a.state+1360),8),none⟩,
   ⟨c.base+762,3,none,none⟩]

def downFieldsEvents (c : Call) : List Observation :=
  [⟨c.base+765,5,none,some ((c.frame+88),8)⟩,
   ⟨c.base+770,7,some ((c.a.state+1344),8),none⟩,
   ⟨c.base+777,5,none,some ((c.frame+96),8)⟩]

def peerFieldEvents (c : Call) : List Observation :=
  [⟨c.base+782,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+787,3,none,none⟩,
   ⟨c.base+790,5,none,some ((c.frame+104),8)⟩]

def actionCursorEvents (c : Call) : List Observation :=
  [⟨c.base+904,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+909,4,some ((c.a.actions+8),8),none⟩,
   ⟨c.base+913,4,some ((c.a.actions+16),8),none⟩,
   ⟨c.base+917,3,none,none⟩]

def actionBodyEvents (c : Call) : List Observation :=
  [⟨c.base+920,3,none,none⟩,
   ⟨c.base+923,4,none,none⟩]

def scaleConstantEvents (c : Call) : List Observation :=
  [⟨c.base+624,10,none,none⟩]

def scaleIndexEvents (c : Call) : List Observation :=
  [⟨c.base+634,4,none,none⟩,
   ⟨c.base+638,4,none,none⟩,
   ⟨c.base+642,4,none,none⟩]

def emptyEvents (c : Call) : List Observation :=
  [⟨c.base+62,4,none,none⟩,
   ⟨c.base+66,6,none,none⟩]

def lastLinkEvents (c : Call) : List Observation :=
  [⟨c.base+322,4,none,none⟩,
   ⟨c.base+326,2,none,none⟩]

def skipKindEvents (c : Call) : List Observation :=
  [⟨c.base+371,4,none,none⟩,
   ⟨c.base+375,2,none,none⟩]

def missingEvents (c : Call) : List Observation :=
  [⟨c.base+381,4,none,none⟩,
   ⟨c.base+385,2,none,none⟩]

def againEvents (c : Call) : List Observation :=
  [⟨c.base+467,5,none,none⟩]

def unboundEvents (c : Call) : List Observation :=
  [⟨c.base+476,4,none,none⟩,
   ⟨c.base+480,6,none,none⟩]

def secondaryEvents (c : Call) : List Observation :=
  [⟨c.base+566,3,none,none⟩,
   ⟨c.base+569,6,none,none⟩]

def noOtherEvents (c : Call) : List Observation :=
  [⟨c.base+595,4,none,none⟩,
   ⟨c.base+599,2,none,none⟩]

def inboundEvents (c : Call) : List Observation :=
  [⟨c.base+826,4,none,none⟩,
   ⟨c.base+830,2,none,none⟩]

def alreadyEvents (c : Call) : List Observation :=
  [⟨c.base+842,4,none,none⟩,
   ⟨c.base+846,2,none,none⟩]

def fullEvents (c : Call) : List Observation :=
  [⟨c.base+898,4,none,none⟩,
   ⟨c.base+902,2,none,none⟩]

def afterUpEvents (c : Call) : List Observation :=
  [⟨c.base+710,5,none,none⟩]

def afterDownEvents (c : Call) : List Observation :=
  [⟨c.base+810,5,none,none⟩]


end Libp2p.ConnTeardown.X86_64
