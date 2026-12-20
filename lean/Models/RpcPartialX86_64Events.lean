import Models.RpcPartialX86_64Entry

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,7,none,none⟩,
   ⟨c.base+7,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+12,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+17,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+22,5,none,some ((c.frame+40),8)⟩]

def getConfigEvents (c : Call) : List Observation :=
  [⟨c.base+27,7,some ((c.a.state+1216),8),none⟩]

def peerAddressEvents (c : Call) : List Observation :=
  [⟨c.base+44,3,some ((c.a.input),8),none⟩,
   ⟨c.base+47,7,some ((c.a.state+1328),8),none⟩,
   ⟨c.base+54,3,none,none⟩,
   ⟨c.base+57,3,none,none⟩,
   ⟨c.base+60,7,none,none⟩,
   ⟨c.base+67,4,none,none⟩,
   ⟨c.base+71,3,none,none⟩]

def peerMaskEvents (c : Call) : List Observation :=
  [⟨c.base+74,4,some ((c.a.peer+72),8),none⟩,
   ⟨c.base+78,4,none,none⟩]

def rememberPeerEvents (c : Call) : List Observation :=
  [⟨c.base+92,3,some ((c.a.peer),8),none⟩,
   ⟨c.base+95,4,none,none⟩,
   ⟨c.base+99,3,none,none⟩,
   ⟨c.base+102,5,none,some ((c.frame+48),8)⟩,
   ⟨c.base+107,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+111,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+116,4,some ((c.a.input+16),8),none⟩,
   ⟨c.base+120,5,none,some ((c.frame+64),8)⟩]

def emptyFieldsEvents (c : Call) : List Observation :=
  [⟨c.base+125,7,none,none⟩,
   ⟨c.base+132,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+137,5,none,some ((c.frame+80),8)⟩,
   ⟨c.base+142,5,none,some ((c.frame+88),8)⟩,
   ⟨c.base+147,5,none,some ((c.frame+96),8)⟩,
   ⟨c.base+152,5,none,some ((c.frame+104),8)⟩,
   ⟨c.base+157,5,none,some ((c.frame+112),8)⟩,
   ⟨c.base+162,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+167,8,none,some ((c.frame+128),8)⟩,
   ⟨c.base+175,8,none,some ((c.frame+136),8)⟩]

def fieldArgsEvents (c : Call) : List Observation :=
  [⟨c.base+183,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+188,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+193,3,none,none⟩,
   ⟨c.base+196,4,none,none⟩,
   ⟨c.base+200,4,none,none⟩,
   ⟨c.base+204,8,none,some ((c.frame+144),8)⟩,
   ⟨c.base+212,5,some ((c.frame+64),8),none⟩,
   ⟨c.base+217,8,none,some ((c.frame+152),8)⟩,
   ⟨c.base+225,8,none,none⟩]

def fieldStatusEvents (c : Call) : List Observation :=
  [⟨c.base+238,8,some ((c.frame+144),8),none⟩]

def advanceFieldEvents (c : Call) : List Observation :=
  [⟨c.base+266,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+271,5,some ((c.frame+64),8),none⟩,
   ⟨c.base+276,8,some ((c.frame+184),8),none⟩,
   ⟨c.base+284,3,none,none⟩,
   ⟨c.base+287,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+292,3,none,none⟩,
   ⟨c.base+295,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+300,8,some ((c.frame+160),8),none⟩]

def bytesFieldEvents (c : Call) : List Observation :=
  [⟨c.base+318,8,some ((c.frame+152),8),none⟩,
   ⟨c.base+326,8,some ((c.frame+168),8),none⟩,
   ⟨c.base+334,3,none,none⟩,
   ⟨c.base+337,8,some ((c.frame+176),8),none⟩]

def captureMetadataEvents (c : Call) : List Observation :=
  [⟨c.base+373,5,none,some ((c.frame+104),8)⟩,
   ⟨c.base+378,5,none,some ((c.frame+112),8)⟩]

def captureTopicEvents (c : Call) : List Observation :=
  [⟨c.base+388,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+393,8,none,some ((c.frame+128),8)⟩]

def captureGroupEvents (c : Call) : List Observation :=
  [⟨c.base+406,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+411,5,none,some ((c.frame+80),8)⟩]

def captureMessageEvents (c : Call) : List Observation :=
  [⟨c.base+421,5,none,some ((c.frame+88),8)⟩,
   ⟨c.base+426,5,none,some ((c.frame+96),8)⟩]

def getGroupEvents (c : Call) : List Observation :=
  [⟨c.base+436,5,some ((c.frame+72),8),none⟩]

def getSizeEvents (c : Call) : List Observation :=
  [⟨c.base+451,8,some ((c.frame+128),8),none⟩]

def startTopicEvents (c : Call) : List Observation :=
  [⟨c.base+482,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+487,5,some ((c.frame+120),8),none⟩,
   ⟨c.base+492,3,none,none⟩,
   ⟨c.base+495,8,none,none⟩,
   ⟨c.base+503,8,none,some ((c.frame+192),8)⟩]

def hashArgsEvents (c : Call) : List Observation :=
  [⟨c.base+536,8,none,none⟩,
   ⟨c.base+544,8,none,none⟩,
   ⟨c.base+552,8,none,none⟩]

def findArgsEvents (c : Call) : List Observation :=
  [⟨c.base+565,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+570,8,none,none⟩,
   ⟨c.base+578,8,none,none⟩]

def getIndexEvents (c : Call) : List Observation :=
  [⟨c.base+591,8,some ((c.frame+464),8),none⟩]

def subscriptionEvents (c : Call) : List Observation :=
  [⟨c.base+605,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+610,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+615,3,some ((c.a.input),8),none⟩,
   ⟨c.base+618,7,some ((c.a.state+1352),8),none⟩,
   ⟨c.base+625,4,none,none⟩,
   ⟨c.base+629,3,none,none⟩,
   ⟨c.base+632,4,none,none⟩,
   ⟨c.base+636,7,some ((c.a.state+1360),8),none⟩,
   ⟨c.base+643,3,none,none⟩,
   ⟨c.base+646,3,none,none⟩]

def saveFlagsEvents (c : Call) (ix : Nat) : List Observation :=
  [⟨c.base+649,3,some (((c.a.sub ix)),8),none⟩,
   ⟨c.base+652,4,none,none⟩,
   ⟨c.base+656,4,none,none⟩,
   ⟨c.base+660,8,none,some ((c.frame+136),8)⟩]

def topicRowEvents (c : Call) : List Observation :=
  [⟨c.base+668,7,none,none⟩,
   ⟨c.base+675,4,none,none⟩,
   ⟨c.base+679,7,some ((c.a.state+1344),8),none⟩,
   ⟨c.base+686,3,none,none⟩,
   ⟨c.base+689,3,none,none⟩]

def topicMaskEvents (c : Call) (ix : Nat) : List Observation :=
  [⟨c.base+692,4,some (((c.a.topic ix)+8),8),none⟩,
   ⟨c.base+696,4,none,none⟩]

def discardEvents (c : Call) : List Observation :=
  [⟨c.base+706,7,none,none⟩,
   ⟨c.base+713,5,none,some ((c.frame+96),8)⟩]

def remainingEvents (c : Call) : List Observation :=
  [⟨c.base+718,5,some ((c.frame+112),8),none⟩,
   ⟨c.base+723,5,some ((c.frame+96),8),none⟩,
   ⟨c.base+728,3,none,none⟩]

def actionArgsEvents (c : Call) : List Observation :=
  [⟨c.base+741,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+746,4,some ((c.a.actions+8),8),none⟩,
   ⟨c.base+750,4,some ((c.a.actions+16),8),none⟩,
   ⟨c.base+754,3,none,none⟩,
   ⟨c.base+757,3,none,none⟩,
   ⟨c.base+760,8,none,some ((c.frame+488),8)⟩,
   ⟨c.base+768,8,some ((c.frame+128),8),none⟩,
   ⟨c.base+776,4,none,none⟩,
   ⟨c.base+780,4,none,none⟩,
   ⟨c.base+784,8,none,some ((c.frame+472),8)⟩,
   ⟨c.base+792,7,none,none⟩,
   ⟨c.base+799,8,none,some ((c.frame+480),8)⟩,
   ⟨c.base+807,8,none,none⟩]

def firstWordsEvents (c : Call) : List Observation :=
  [⟨c.base+830,8,some ((c.frame+488),8),none⟩,
   ⟨c.base+838,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+843,4,none,some ((c.a.dest+16),8)⟩,
   ⟨c.base+847,8,some ((c.frame+136),8),none⟩,
   ⟨c.base+855,4,none,some ((c.a.dest+24),8)⟩,
   ⟨c.base+859,8,some ((c.frame+128),8),none⟩,
   ⟨c.base+867,4,none,some ((c.a.dest+32),8)⟩]

def groupWordsEvents (c : Call) : List Observation :=
  [⟨c.base+871,5,some ((c.frame+72),8),none⟩,
   ⟨c.base+876,4,none,some ((c.a.dest+40),8)⟩,
   ⟨c.base+880,5,some ((c.frame+80),8),none⟩,
   ⟨c.base+885,4,none,some ((c.a.dest+48),8)⟩,
   ⟨c.base+889,5,some ((c.frame+112),8),none⟩,
   ⟨c.base+894,4,none,some ((c.a.dest+64),8)⟩]

def metadataOffsetEvents (c : Call) : List Observation :=
  [⟨c.base+904,5,some ((c.frame+104),8),none⟩,
   ⟨c.base+909,4,none,some ((c.a.dest+56),8)⟩]

def messageSizeEvents (c : Call) : List Observation :=
  [⟨c.base+913,5,some ((c.frame+96),8),none⟩,
   ⟨c.base+918,4,none,some ((c.a.dest+80),8)⟩]

def messageOffsetEvents (c : Call) : List Observation :=
  [⟨c.base+928,5,some ((c.frame+88),8),none⟩,
   ⟨c.base+933,4,none,some ((c.a.dest+72),8)⟩]

def startNameEvents (c : Call) : List Observation :=
  [⟨c.base+937,3,none,none⟩,
   ⟨c.base+940,4,none,none⟩,
   ⟨c.base+944,8,none,none⟩,
   ⟨c.base+952,8,some ((c.frame+128),8),none⟩]

def oneEvents (c : Call) : List Observation :=
  [⟨c.base+985,7,none,none⟩]

def zeroResultEvents (c : Call) : List Observation :=
  [⟨c.base+994,7,none,none⟩]

def saveOutcomeEvents (c : Call) : List Observation :=
  [⟨c.base+1001,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+1006,3,none,some ((c.a.retained),8)⟩]

def stageOneEvents (c : Call) (x y : Word) : List Observation :=
  [⟨c.base+511,4,some ((x),1),none⟩,
   ⟨c.base+515,3,none,some ((y),1)⟩]

def publishOneEvents (c : Call) (x y : Word) : List Observation :=
  [⟨c.base+960,4,some ((x),1),none⟩,
   ⟨c.base+964,3,none,some ((y),1)⟩]

def stageIncEvents (c : Call) : List Observation :=
  [⟨c.base+518,4,none,none⟩,
   ⟨c.base+522,4,none,none⟩,
   ⟨c.base+526,4,none,none⟩]

def publishIncEvents (c : Call) : List Observation :=
  [⟨c.base+967,4,none,none⟩,
   ⟨c.base+971,4,none,none⟩,
   ⟨c.base+975,4,none,none⟩]

def disabledEvents (c : Call) : List Observation :=
  [⟨c.base+34,4,none,none⟩,
   ⟨c.base+38,6,none,none⟩]

def unsupportedEvents (c : Call) : List Observation :=
  [⟨c.base+82,4,none,none⟩,
   ⟨c.base+86,6,none,none⟩]

def parsedEvents (c : Call) : List Observation :=
  [⟨c.base+246,4,none,none⟩,
   ⟨c.base+250,6,none,none⟩]

def malformedEvents (c : Call) : List Observation :=
  [⟨c.base+256,4,none,none⟩,
   ⟨c.base+260,6,none,none⟩]

def scalarEvents (c : Call) : List Observation :=
  [⟨c.base+308,4,none,none⟩,
   ⟨c.base+312,6,none,none⟩]

def isTopicEvents (c : Call) : List Observation :=
  [⟨c.base+345,4,none,none⟩,
   ⟨c.base+349,2,none,none⟩]

def isGroupEvents (c : Call) : List Observation :=
  [⟨c.base+351,4,none,none⟩,
   ⟨c.base+355,2,none,none⟩]

def isMessageEvents (c : Call) : List Observation :=
  [⟨c.base+357,4,none,none⟩,
   ⟨c.base+361,2,none,none⟩]

def unknownEvents (c : Call) : List Observation :=
  [⟨c.base+363,4,none,none⟩,
   ⟨c.base+367,6,none,none⟩]

def metadataDoneEvents (c : Call) : List Observation :=
  [⟨c.base+383,5,none,none⟩]

def topicDoneEvents (c : Call) : List Observation :=
  [⟨c.base+401,5,none,none⟩]

def groupDoneEvents (c : Call) : List Observation :=
  [⟨c.base+416,5,none,none⟩]

def messageDoneEvents (c : Call) : List Observation :=
  [⟨c.base+431,5,none,none⟩]

def absentGroupEvents (c : Call) : List Observation :=
  [⟨c.base+441,4,none,none⟩,
   ⟨c.base+445,6,none,none⟩]

def emptyTopicEvents (c : Call) : List Observation :=
  [⟨c.base+459,4,none,none⟩,
   ⟨c.base+463,6,none,none⟩]

def longTopicEvents (c : Call) : List Observation :=
  [⟨c.base+469,7,none,none⟩,
   ⟨c.base+476,6,none,none⟩]

def stageMoreEvents (c : Call) : List Observation :=
  [⟨c.base+530,4,none,none⟩,
   ⟨c.base+534,2,none,none⟩]

def missingEvents (c : Call) : List Observation :=
  [⟨c.base+599,4,none,none⟩,
   ⟨c.base+603,2,none,none⟩]

def wantedEvents (c : Call) : List Observation :=
  [⟨c.base+700,4,none,none⟩,
   ⟨c.base+704,2,none,none⟩]

def nothingLeftEvents (c : Call) : List Observation :=
  [⟨c.base+731,4,none,none⟩,
   ⟨c.base+735,6,none,none⟩]

def overflowEvents (c : Call) : List Observation :=
  [⟨c.base+820,4,none,none⟩,
   ⟨c.base+824,6,none,none⟩]

def emptyMetadataEvents (c : Call) : List Observation :=
  [⟨c.base+898,4,none,none⟩,
   ⟨c.base+902,2,none,none⟩]

def emptyMessageEvents (c : Call) : List Observation :=
  [⟨c.base+922,4,none,none⟩,
   ⟨c.base+926,2,none,none⟩]

def publishMoreEvents (c : Call) : List Observation :=
  [⟨c.base+979,4,none,none⟩,
   ⟨c.base+983,2,none,none⟩]

def acceptedEvents (c : Call) : List Observation :=
  [⟨c.base+992,2,none,none⟩]

def stageBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => stageOneEvents c x y ++ stageIncEvents c ++ stageMoreEvents c ++
      stageBytesEvents c (x+1) (y+1) k

def publishBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => publishOneEvents c x y ++ publishIncEvents c ++ publishMoreEvents c ++
      publishBytesEvents c (x+1) (y+1) k


end Libp2p.RpcPartial.X86_64
