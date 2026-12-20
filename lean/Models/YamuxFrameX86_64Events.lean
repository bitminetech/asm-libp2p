import Models.YamuxFrameX86_64Entry

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,7,none,none⟩,
   ⟨c.base+7,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+12,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+17,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+22,5,none,some ((c.frame+56),8)⟩]

def versionByteEvents (c : Call) : List Observation :=
  [⟨c.base+27,3,some ((c.a.input),8),none⟩,
   ⟨c.base+30,5,none,some ((c.frame+48),8)⟩,
   ⟨c.base+35,3,none,none⟩,
   ⟨c.base+38,7,some ((c.a.connection+1432),8),none⟩,
   ⟨c.base+45,3,none,none⟩,
   ⟨c.base+48,7,none,none⟩]

def typeFlagsEvents (c : Call) : List Observation :=
  [⟨c.base+65,3,none,none⟩,
   ⟨c.base+68,4,none,none⟩,
   ⟨c.base+72,7,none,none⟩,
   ⟨c.base+79,5,none,some ((c.frame+104),8)⟩,
   ⟨c.base+84,3,none,none⟩,
   ⟨c.base+87,4,none,none⟩,
   ⟨c.base+91,7,none,none⟩,
   ⟨c.base+98,4,none,none⟩,
   ⟨c.base+102,3,none,none⟩,
   ⟨c.base+105,4,none,none⟩,
   ⟨c.base+109,7,none,none⟩,
   ⟨c.base+116,3,none,none⟩,
   ⟨c.base+119,5,none,some ((c.frame+112),8)⟩]

def streamIDEvents (c : Call) : List Observation :=
  [⟨c.base+124,3,none,none⟩,
   ⟨c.base+127,4,none,none⟩,
   ⟨c.base+131,7,none,none⟩,
   ⟨c.base+138,4,none,none⟩,
   ⟨c.base+142,3,none,none⟩,
   ⟨c.base+145,4,none,none⟩,
   ⟨c.base+149,7,none,none⟩,
   ⟨c.base+156,3,none,none⟩,
   ⟨c.base+159,4,none,none⟩,
   ⟨c.base+163,3,none,none⟩,
   ⟨c.base+166,4,none,none⟩,
   ⟨c.base+170,7,none,none⟩,
   ⟨c.base+177,3,none,none⟩,
   ⟨c.base+180,4,none,none⟩,
   ⟨c.base+184,3,none,none⟩,
   ⟨c.base+187,4,none,none⟩,
   ⟨c.base+191,3,none,none⟩,
   ⟨c.base+194,5,none,some ((c.frame+72),8)⟩]

def sizeBytesEvents (c : Call) : List Observation :=
  [⟨c.base+199,7,some ((c.a.connection+1440),8),none⟩,
   ⟨c.base+206,3,none,none⟩,
   ⟨c.base+209,7,none,none⟩,
   ⟨c.base+216,4,none,none⟩,
   ⟨c.base+220,3,none,none⟩,
   ⟨c.base+223,4,none,none⟩,
   ⟨c.base+227,7,none,none⟩,
   ⟨c.base+234,3,none,none⟩,
   ⟨c.base+237,4,none,none⟩,
   ⟨c.base+241,3,none,none⟩,
   ⟨c.base+244,4,none,none⟩,
   ⟨c.base+248,7,none,none⟩,
   ⟨c.base+255,3,none,none⟩,
   ⟨c.base+258,4,none,none⟩,
   ⟨c.base+262,3,none,none⟩,
   ⟨c.base+265,4,none,none⟩,
   ⟨c.base+269,7,none,none⟩,
   ⟨c.base+276,3,none,none⟩,
   ⟨c.base+279,5,none,some ((c.frame+40),8)⟩,
   ⟨c.base+284,5,some ((c.frame+104),8),none⟩]

def fetchIDEvents (c : Call) : List Observation :=
  [⟨c.base+309,5,some ((c.frame+72),8),none⟩]

def chooseArgsEvents (c : Call) : List Observation :=
  [⟨c.base+324,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+329,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+334,5,some ((c.frame+112),8),none⟩,
   ⟨c.base+339,4,none,none⟩,
   ⟨c.base+343,7,none,none⟩,
   ⟨c.base+350,3,none,none⟩,
   ⟨c.base+353,5,none,some ((c.frame+80),8)⟩,
   ⟨c.base+358,5,none,none⟩,
   ⟨c.base+363,5,none,none⟩]

def testSynEvents (c : Call) : List Observation :=
  [⟨c.base+1048,5,some ((c.frame+112),8),none⟩,
   ⟨c.base+1053,4,none,none⟩]

def getCountEvents (c : Call) : List Observation :=
  [⟨c.base+1067,7,some ((c.a.connection+1496),8),none⟩]

def ping0Events (c : Call) : List Observation :=
  [⟨c.base+1096,7,some ((c.a.connection+1504),8),none⟩,
   ⟨c.base+1103,4,none,none⟩,
   ⟨c.base+1107,4,none,none⟩,
   ⟨c.base+1111,3,none,none⟩,
   ⟨c.base+1114,7,none,some ((c.a.connection+1504),8)⟩]

def ping1Events (c : Call) : List Observation :=
  [⟨c.base+1123,7,some ((c.a.connection+1504),8),none⟩,
   ⟨c.base+1130,4,none,none⟩,
   ⟨c.base+1134,4,none,none⟩,
   ⟨c.base+1138,4,none,none⟩,
   ⟨c.base+1142,3,none,none⟩,
   ⟨c.base+1145,7,none,some ((c.a.connection+1504),8)⟩]

def ping2Events (c : Call) : List Observation :=
  [⟨c.base+1160,7,some ((c.a.connection+1512),8),none⟩,
   ⟨c.base+1167,4,none,none⟩,
   ⟨c.base+1171,4,none,none⟩,
   ⟨c.base+1175,3,none,none⟩,
   ⟨c.base+1178,7,none,some ((c.a.connection+1512),8)⟩]

def ping3Events (c : Call) : List Observation :=
  [⟨c.base+1187,7,some ((c.a.connection+1512),8),none⟩,
   ⟨c.base+1194,4,none,none⟩,
   ⟨c.base+1198,4,none,none⟩,
   ⟨c.base+1202,4,none,none⟩,
   ⟨c.base+1206,3,none,none⟩,
   ⟨c.base+1209,7,none,some ((c.a.connection+1512),8)⟩]

def bumpCountEvents (c : Call) : List Observation :=
  [⟨c.base+1216,4,none,none⟩,
   ⟨c.base+1220,7,none,some ((c.a.connection+1496),8)⟩]

def getMatchEvents (c : Call) : List Observation :=
  [⟨c.base+373,5,some ((c.frame+88),8),none⟩]

def setFlagsEvents (c : Call) : List Observation :=
  [⟨c.base+388,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+393,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+398,3,none,none⟩,
   ⟨c.base+401,5,some ((c.frame+112),8),none⟩,
   ⟨c.base+406,7,none,some ((c.a.connection+1480),8)⟩]

def indexArgsEvents (c : Call) : List Observation :=
  [⟨c.base+423,5,none,none⟩,
   ⟨c.base+428,5,none,none⟩]

def setIndexEvents (c : Call) : List Observation :=
  [⟨c.base+438,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+443,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+448,3,none,none⟩,
   ⟨c.base+451,5,some ((c.frame+96),8),none⟩,
   ⟨c.base+456,7,none,some ((c.a.connection+1464),8)⟩]

def getSlotEvents (c : Call) : List Observation :=
  [⟨c.base+463,5,some ((c.frame+88),8),none⟩,
   ⟨c.base+468,3,none,none⟩,
   ⟨c.base+471,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+476,5,some ((c.frame+104),8),none⟩]

def getWindowEvents (c : Call) : List Observation :=
  [⟨c.base+487,4,some ((c.a.row+72),8),none⟩]

def setLengthEvents (c : Call) : List Observation :=
  [⟨c.base+501,7,none,some ((c.a.connection+1472),8)⟩]

def addCreditEvents (c : Call) : List Observation :=
  [⟨c.base+520,4,some ((c.a.row+64),8),none⟩,
   ⟨c.base+524,3,none,none⟩,
   ⟨c.base+527,4,none,some ((c.a.row+64),8)⟩]

def finishArgsEvents (c : Call) : List Observation :=
  [⟨c.base+982,5,none,none⟩,
   ⟨c.base+987,5,some ((c.frame+24),8),none⟩]

def failureArgsEvents (c : Call) : List Observation :=
  [⟨c.base+1229,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+1234,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+1239,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+1244,5,some ((c.frame+32),8),none⟩]

def dropIndexEvents (c : Call) : List Observation :=
  [⟨c.base+1002,7,none,none⟩,
   ⟨c.base+1009,7,none,some ((c.a.connection+1464),8)⟩]

def getTypeEvents (c : Call) : List Observation :=
  [⟨c.base+1016,5,some ((c.frame+104),8),none⟩]

def dropLengthEvents (c : Call) : List Observation :=
  [⟨c.base+1031,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+1036,7,none,some ((c.a.connection+1472),8)⟩]

def selectStreamEvents (c : Call) : List Observation :=
  [⟨c.base+531,5,some ((c.frame+88),8),none⟩,
   ⟨c.base+536,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+541,3,none,none⟩,
   ⟨c.base+544,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+549,8,none,some ((c.frame+240),8)⟩,
   ⟨c.base+557,7,none,none⟩,
   ⟨c.base+564,8,none,some ((c.frame+248),8)⟩]

def setHandleEvents (c : Call) : List Observation :=
  [⟨c.base+572,3,some ((c.a.row),8),none⟩,
   ⟨c.base+575,4,none,none⟩,
   ⟨c.base+579,3,none,none⟩,
   ⟨c.base+582,8,none,some ((c.frame+224),8)⟩,
   ⟨c.base+590,7,none,none⟩,
   ⟨c.base+597,8,none,some ((c.frame+232),8)⟩,
   ⟨c.base+605,7,some ((c.a.connection+1480),8),none⟩,
   ⟨c.base+612,4,none,none⟩]

def setReleaseEvents (c : Call) : List Observation :=
  [⟨c.base+626,5,none,some ((c.frame+88),8)⟩,
   ⟨c.base+631,3,none,none⟩,
   ⟨c.base+634,7,some ((c.a.row+312),8),none⟩,
   ⟨c.base+641,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+646,7,some ((c.a.row+288),8),none⟩,
   ⟨c.base+653,5,none,some ((c.frame+80),8)⟩]

def copyConnEvents (c : Call) : List Observation :=
  [⟨c.base+658,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+663,5,none,some ((c.frame+96),8)⟩,
   ⟨c.base+668,7,none,none⟩,
   ⟨c.base+675,5,none,some ((c.frame+104),8)⟩,
   ⟨c.base+680,7,some ((c.a.connection+1528),8),none⟩,
   ⟨c.base+687,8,none,some ((c.frame+176),8)⟩,
   ⟨c.base+695,7,some ((c.a.connection+1544),8),none⟩,
   ⟨c.base+702,8,none,some ((c.frame+184),8)⟩]

def copyStreamEvents (c : Call) : List Observation :=
  [⟨c.base+710,4,some ((c.a.row+24),8),none⟩,
   ⟨c.base+714,8,none,some ((c.frame+128),8)⟩,
   ⟨c.base+722,4,some ((c.a.row+96),8),none⟩,
   ⟨c.base+726,8,none,some ((c.frame+136),8)⟩,
   ⟨c.base+734,4,some ((c.a.row+104),8),none⟩,
   ⟨c.base+738,8,none,some ((c.frame+144),8)⟩,
   ⟨c.base+746,3,some ((c.a.row),8),none⟩,
   ⟨c.base+749,4,none,none⟩,
   ⟨c.base+753,4,none,none⟩,
   ⟨c.base+757,8,none,some ((c.frame+152),8)⟩,
   ⟨c.base+765,7,none,none⟩,
   ⟨c.base+772,8,none,some ((c.frame+192),8)⟩]

def loadPrevEvents (c : Call) : List Observation :=
  [⟨c.base+780,4,some ((c.a.row+120),8),none⟩,
   ⟨c.base+784,8,none,some ((c.frame+168),8)⟩,
   ⟨c.base+792,7,some ((c.a.state+1312),8),none⟩]

def linkPrevEvents (c : Call) : List Observation :=
  [⟨c.base+805,7,none,none⟩,
   ⟨c.base+812,4,none,none⟩,
   ⟨c.base+816,3,none,none⟩,
   ⟨c.base+819,4,none,none⟩,
   ⟨c.base+823,5,none,some ((c.frame+104),8)⟩]

def loadNextEvents (c : Call) : List Observation :=
  [⟨c.base+828,4,some ((c.a.row+112),8),none⟩,
   ⟨c.base+832,8,none,some ((c.frame+160),8)⟩,
   ⟨c.base+840,7,none,none⟩,
   ⟨c.base+847,5,none,some ((c.frame+112),8)⟩]

def linkNextEvents (c : Call) : List Observation :=
  [⟨c.base+858,7,none,none⟩,
   ⟨c.base+865,4,none,none⟩,
   ⟨c.base+869,3,none,none⟩,
   ⟨c.base+872,4,none,none⟩,
   ⟨c.base+876,5,none,some ((c.frame+112),8)⟩]

def getKindEvents (c : Call) : List Observation :=
  [⟨c.base+881,7,none,none⟩,
   ⟨c.base+888,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+893,4,some ((c.a.row+32),8),none⟩,
   ⟨c.base+897,4,none,none⟩]

def getPeerEvents (c : Call) : List Observation :=
  [⟨c.base+907,4,some ((c.a.row+56),8),none⟩]

def locatePeerEvents (c : Call) : List Observation :=
  [⟨c.base+917,7,none,none⟩,
   ⟨c.base+924,4,none,none⟩,
   ⟨c.base+928,7,some ((c.a.state+1328),8),none⟩,
   ⟨c.base+935,3,none,none⟩,
   ⟨c.base+938,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+943,3,none,none⟩]

def copyPeerEvents (c : Call) : List Observation :=
  [⟨c.base+946,4,some ((c.a.gossip+80),8),none⟩,
   ⟨c.base+950,8,none,some ((c.frame+200),8)⟩,
   ⟨c.base+958,4,some ((c.a.gossip+88),8),none⟩,
   ⟨c.base+962,8,none,some ((c.frame+208),8)⟩,
   ⟨c.base+970,4,some ((c.a.gossip+72),8),none⟩,
   ⟨c.base+974,8,none,some ((c.frame+216),8)⟩]

def badVersionEvents (c : Call) : List Observation :=
  [⟨c.base+55,4,none,none⟩,
   ⟨c.base+59,6,none,none⟩]

def isPingEvents (c : Call) : List Observation :=
  [⟨c.base+289,4,none,none⟩,
   ⟨c.base+293,6,none,none⟩]

def badTypeEvents (c : Call) : List Observation :=
  [⟨c.base+299,4,none,none⟩,
   ⟨c.base+303,6,none,none⟩]

def zeroIDEvents (c : Call) : List Observation :=
  [⟨c.base+314,4,none,none⟩,
   ⟨c.base+318,6,none,none⟩]

def rejectedEvents (c : Call) : List Observation :=
  [⟨c.base+378,4,none,none⟩,
   ⟨c.base+382,6,none,none⟩]

def absentEvents (c : Call) : List Observation :=
  [⟨c.base+413,4,none,none⟩,
   ⟨c.base+417,6,none,none⟩]

def windowEvents (c : Call) : List Observation :=
  [⟨c.base+481,4,none,none⟩,
   ⟨c.base+485,2,none,none⟩]

def enoughEvents (c : Call) : List Observation :=
  [⟨c.base+491,3,none,none⟩,
   ⟨c.base+494,2,none,none⟩]

def overflowEvents (c : Call) : List Observation :=
  [⟨c.base+496,5,none,none⟩]

def hasDataEvents (c : Call) : List Observation :=
  [⟨c.base+508,4,none,none⟩,
   ⟨c.base+512,6,none,none⟩]

def afterDataEvents (c : Call) : List Observation :=
  [⟨c.base+518,2,none,none⟩]

def skipReleaseEvents (c : Call) : List Observation :=
  [⟨c.base+616,4,none,none⟩,
   ⟨c.base+620,6,none,none⟩]

def noPrevEvents (c : Call) : List Observation :=
  [⟨c.base+799,4,none,none⟩,
   ⟨c.base+803,2,none,none⟩]

def noNextEvents (c : Call) : List Observation :=
  [⟨c.base+852,4,none,none⟩,
   ⟨c.base+856,2,none,none⟩]

def otherKindEvents (c : Call) : List Observation :=
  [⟨c.base+901,4,none,none⟩,
   ⟨c.base+905,2,none,none⟩]

def noPeerEvents (c : Call) : List Observation :=
  [⟨c.base+911,4,none,none⟩,
   ⟨c.base+915,2,none,none⟩]

def afterFinishEvents (c : Call) : List Observation :=
  [⟨c.base+997,5,none,none⟩]

def noLengthEvents (c : Call) : List Observation :=
  [⟨c.base+1021,4,none,none⟩,
   ⟨c.base+1025,6,none,none⟩]

def afterAbsentEvents (c : Call) : List Observation :=
  [⟨c.base+1043,5,none,none⟩]

def noSynEvents (c : Call) : List Observation :=
  [⟨c.base+1057,4,none,none⟩,
   ⟨c.base+1061,6,none,none⟩]

def fullEvents (c : Call) : List Observation :=
  [⟨c.base+1074,4,none,none⟩,
   ⟨c.base+1078,6,none,none⟩]

def upperEvents (c : Call) : List Observation :=
  [⟨c.base+1084,4,none,none⟩,
   ⟨c.base+1088,2,none,none⟩]

def oddFirstEvents (c : Call) : List Observation :=
  [⟨c.base+1090,4,none,none⟩,
   ⟨c.base+1094,2,none,none⟩]

def firstQueuedEvents (c : Call) : List Observation :=
  [⟨c.base+1121,2,none,none⟩]

def secondQueuedEvents (c : Call) : List Observation :=
  [⟨c.base+1152,2,none,none⟩]

def oddLastEvents (c : Call) : List Observation :=
  [⟨c.base+1154,4,none,none⟩,
   ⟨c.base+1158,2,none,none⟩]

def thirdQueuedEvents (c : Call) : List Observation :=
  [⟨c.base+1185,2,none,none⟩]

def afterPingEvents (c : Call) : List Observation :=
  [⟨c.base+1227,2,none,none⟩]


end Libp2p.YamuxFrame.X86_64
