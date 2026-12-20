import Models.MplexFrameX86_64Entry

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,7,none,none⟩,
   ⟨c.base+7,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+12,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+17,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+22,5,none,some ((c.frame+56),8)⟩]

def getLengthEvents (c : Call) : List Observation :=
  [⟨c.base+27,3,some ((c.a.input),8),none⟩,
   ⟨c.base+30,5,none,some ((c.frame+48),8)⟩,
   ⟨c.base+35,4,some ((c.a.input+16),8),none⟩,
   ⟨c.base+39,7,none,none⟩,
   ⟨c.base+46,4,none,none⟩,
   ⟨c.base+50,4,none,none⟩]

def getIDEvents (c : Call) : List Observation :=
  [⟨c.base+63,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+67,4,none,none⟩]

def getFlagEvents (c : Call) : List Observation :=
  [⟨c.base+81,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+85,4,none,none⟩]

def initFrameEvents (c : Call) : List Observation :=
  [⟨c.base+99,3,none,none⟩,
   ⟨c.base+102,7,none,some ((c.a.connection+1472),8)⟩,
   ⟨c.base+109,7,none,none⟩,
   ⟨c.base+116,7,none,some ((c.a.connection+1464),8)⟩,
   ⟨c.base+123,7,none,none⟩,
   ⟨c.base+130,7,none,some ((c.a.connection+1480),8)⟩]

def findArgsEvents (c : Call) : List Observation :=
  [⟨c.base+137,7,some ((c.a.connection+1520),8),none⟩,
   ⟨c.base+144,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+149,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+153,4,none,none⟩,
   ⟨c.base+157,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+162,4,none,none⟩,
   ⟨c.base+166,5,none,some ((c.frame+80),8)⟩,
   ⟨c.base+171,5,none,none⟩,
   ⟨c.base+176,5,none,none⟩]

def getMatchEvents (c : Call) : List Observation :=
  [⟨c.base+186,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+191,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+195,4,none,none⟩,
   ⟨c.base+199,5,some ((c.frame+88),8),none⟩]

def createArgsEvents (c : Call) : List Observation :=
  [⟨c.base+220,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+225,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+230,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+235,5,none,none⟩,
   ⟨c.base+240,5,none,none⟩]

def getSlotEvents (c : Call) : List Observation :=
  [⟨c.base+250,5,some ((c.frame+88),8),none⟩]

def resetWordsEvents (c : Call) : List Observation :=
  [⟨c.base+265,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+270,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+275,3,none,none⟩,
   ⟨c.base+278,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+283,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+287,4,none,none⟩,
   ⟨c.base+291,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+296,7,none,none⟩,
   ⟨c.base+303,5,none,some ((c.frame+72),8)⟩]

def resetArgsEvents (c : Call) : List Observation :=
  [⟨c.base+308,5,some ((c.frame+72),8),none⟩,
   ⟨c.base+313,5,none,none⟩]

def indexArgsEvents (c : Call) : List Observation :=
  [⟨c.base+338,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+343,5,none,none⟩,
   ⟨c.base+348,5,none,none⟩]

def setIndexEvents (c : Call) : List Observation :=
  [⟨c.base+358,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+363,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+368,3,none,none⟩,
   ⟨c.base+371,5,some ((c.frame+96),8),none⟩,
   ⟨c.base+376,7,none,some ((c.a.connection+1464),8)⟩]

def dataFlagEvents (c : Call) : List Observation :=
  [⟨c.base+383,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+388,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+392,4,none,none⟩]

def dataLengthEvents (c : Call) : List Observation :=
  [⟨c.base+402,4,some ((c.a.input+16),8),none⟩]

def dropIndexEvents (c : Call) : List Observation :=
  [⟨c.base+416,7,none,none⟩,
   ⟨c.base+423,7,none,some ((c.a.connection+1464),8)⟩]

def finValueEvents (c : Call) : List Observation :=
  [⟨c.base+441,7,none,none⟩]

def rstValueEvents (c : Call) : List Observation :=
  [⟨c.base+450,7,none,none⟩]

def setSignalEvents (c : Call) : List Observation :=
  [⟨c.base+457,7,none,some ((c.a.connection+1480),8)⟩]

def signalLengthEvents (c : Call) : List Observation :=
  [⟨c.base+464,4,some ((c.a.input+16),8),none⟩]

def finishArgsEvents (c : Call) : List Observation :=
  [⟨c.base+925,5,none,none⟩,
   ⟨c.base+930,5,some ((c.frame+24),8),none⟩]

def failureArgsEvents (c : Call) : List Observation :=
  [⟨c.base+942,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+947,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+952,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+957,5,some ((c.frame+32),8),none⟩]

def selectStreamEvents (c : Call) : List Observation :=
  [⟨c.base+478,5,some ((c.frame+88),8),none⟩,
   ⟨c.base+483,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+488,3,none,none⟩,
   ⟨c.base+491,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+496,8,none,some ((c.frame+240),8)⟩,
   ⟨c.base+504,7,none,none⟩,
   ⟨c.base+511,8,none,some ((c.frame+248),8)⟩]

def setHandleEvents (c : Call) : List Observation :=
  [⟨c.base+519,3,some ((c.a.row),8),none⟩,
   ⟨c.base+522,4,none,none⟩,
   ⟨c.base+526,3,none,none⟩,
   ⟨c.base+529,8,none,some ((c.frame+224),8)⟩,
   ⟨c.base+537,7,none,none⟩,
   ⟨c.base+544,8,none,some ((c.frame+232),8)⟩,
   ⟨c.base+552,7,some ((c.a.connection+1480),8),none⟩]

def setReleaseEvents (c : Call) : List Observation :=
  [⟨c.base+569,5,none,some ((c.frame+88),8)⟩,
   ⟨c.base+574,3,none,none⟩,
   ⟨c.base+577,7,some ((c.a.row+312),8),none⟩,
   ⟨c.base+584,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+589,7,some ((c.a.row+288),8),none⟩,
   ⟨c.base+596,5,none,some ((c.frame+80),8)⟩]

def copyConnEvents (c : Call) : List Observation :=
  [⟨c.base+601,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+606,5,none,some ((c.frame+96),8)⟩,
   ⟨c.base+611,7,none,none⟩,
   ⟨c.base+618,5,none,some ((c.frame+104),8)⟩,
   ⟨c.base+623,7,some ((c.a.connection+1528),8),none⟩,
   ⟨c.base+630,8,none,some ((c.frame+176),8)⟩,
   ⟨c.base+638,7,some ((c.a.connection+1544),8),none⟩,
   ⟨c.base+645,8,none,some ((c.frame+184),8)⟩]

def copyStreamEvents (c : Call) : List Observation :=
  [⟨c.base+653,4,some ((c.a.row+24),8),none⟩,
   ⟨c.base+657,8,none,some ((c.frame+128),8)⟩,
   ⟨c.base+665,4,some ((c.a.row+96),8),none⟩,
   ⟨c.base+669,8,none,some ((c.frame+136),8)⟩,
   ⟨c.base+677,4,some ((c.a.row+104),8),none⟩,
   ⟨c.base+681,8,none,some ((c.frame+144),8)⟩,
   ⟨c.base+689,3,some ((c.a.row),8),none⟩,
   ⟨c.base+692,4,none,none⟩,
   ⟨c.base+696,4,none,none⟩,
   ⟨c.base+700,8,none,some ((c.frame+152),8)⟩,
   ⟨c.base+708,7,none,none⟩,
   ⟨c.base+715,8,none,some ((c.frame+192),8)⟩]

def loadPrevEvents (c : Call) : List Observation :=
  [⟨c.base+723,4,some ((c.a.row+120),8),none⟩,
   ⟨c.base+727,8,none,some ((c.frame+168),8)⟩,
   ⟨c.base+735,7,some ((c.a.state+1312),8),none⟩]

def linkPrevEvents (c : Call) : List Observation :=
  [⟨c.base+748,7,none,none⟩,
   ⟨c.base+755,4,none,none⟩,
   ⟨c.base+759,3,none,none⟩,
   ⟨c.base+762,4,none,none⟩,
   ⟨c.base+766,5,none,some ((c.frame+104),8)⟩]

def loadNextEvents (c : Call) : List Observation :=
  [⟨c.base+771,4,some ((c.a.row+112),8),none⟩,
   ⟨c.base+775,8,none,some ((c.frame+160),8)⟩,
   ⟨c.base+783,7,none,none⟩,
   ⟨c.base+790,5,none,some ((c.frame+112),8)⟩]

def linkNextEvents (c : Call) : List Observation :=
  [⟨c.base+801,7,none,none⟩,
   ⟨c.base+808,4,none,none⟩,
   ⟨c.base+812,3,none,none⟩,
   ⟨c.base+815,4,none,none⟩,
   ⟨c.base+819,5,none,some ((c.frame+112),8)⟩]

def getKindEvents (c : Call) : List Observation :=
  [⟨c.base+824,7,none,none⟩,
   ⟨c.base+831,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+836,4,some ((c.a.row+32),8),none⟩,
   ⟨c.base+840,4,none,none⟩]

def getPeerEvents (c : Call) : List Observation :=
  [⟨c.base+850,4,some ((c.a.row+56),8),none⟩]

def locatePeerEvents (c : Call) : List Observation :=
  [⟨c.base+860,7,none,none⟩,
   ⟨c.base+867,4,none,none⟩,
   ⟨c.base+871,7,some ((c.a.state+1328),8),none⟩,
   ⟨c.base+878,3,none,none⟩,
   ⟨c.base+881,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+886,3,none,none⟩]

def copyPeerEvents (c : Call) : List Observation :=
  [⟨c.base+889,4,some ((c.a.gossip+80),8),none⟩,
   ⟨c.base+893,8,none,some ((c.frame+200),8)⟩,
   ⟨c.base+901,4,some ((c.a.gossip+88),8),none⟩,
   ⟨c.base+905,8,none,some ((c.frame+208),8)⟩,
   ⟨c.base+913,4,some ((c.a.gossip+72),8),none⟩,
   ⟨c.base+917,8,none,some ((c.frame+216),8)⟩]

def tooLongEvents (c : Call) : List Observation :=
  [⟨c.base+54,3,none,none⟩,
   ⟨c.base+57,6,none,none⟩]

def badIDEvents (c : Call) : List Observation :=
  [⟨c.base+71,4,none,none⟩,
   ⟨c.base+75,6,none,none⟩]

def reservedEvents (c : Call) : List Observation :=
  [⟨c.base+89,4,none,none⟩,
   ⟨c.base+93,6,none,none⟩]

def existingEvents (c : Call) : List Observation :=
  [⟨c.base+204,4,none,none⟩,
   ⟨c.base+208,2,none,none⟩]

def duplicateEvents (c : Call) : List Observation :=
  [⟨c.base+210,4,none,none⟩,
   ⟨c.base+214,6,none,none⟩]

def createdEvents (c : Call) : List Observation :=
  [⟨c.base+255,4,none,none⟩,
   ⟨c.base+259,6,none,none⟩]

def afterResetEvents (c : Call) : List Observation :=
  [⟨c.base+323,5,none,none⟩]

def missingEvents (c : Call) : List Observation :=
  [⟨c.base+328,4,none,none⟩,
   ⟨c.base+332,6,none,none⟩]

def signaledEvents (c : Call) : List Observation :=
  [⟨c.base+396,4,none,none⟩,
   ⟨c.base+400,2,none,none⟩]

def hasDataEvents (c : Call) : List Observation :=
  [⟨c.base+406,4,none,none⟩,
   ⟨c.base+410,6,none,none⟩]

def afterDataEvents (c : Call) : List Observation :=
  [⟨c.base+430,5,none,none⟩]

def isResetEvents (c : Call) : List Observation :=
  [⟨c.base+435,4,none,none⟩,
   ⟨c.base+439,2,none,none⟩]

def afterFinEvents (c : Call) : List Observation :=
  [⟨c.base+448,2,none,none⟩]

def deferSignalEvents (c : Call) : List Observation :=
  [⟨c.base+468,4,none,none⟩,
   ⟨c.base+472,6,none,none⟩]

def skipReleaseEvents (c : Call) : List Observation :=
  [⟨c.base+559,4,none,none⟩,
   ⟨c.base+563,6,none,none⟩]

def noPrevEvents (c : Call) : List Observation :=
  [⟨c.base+742,4,none,none⟩,
   ⟨c.base+746,2,none,none⟩]

def noNextEvents (c : Call) : List Observation :=
  [⟨c.base+795,4,none,none⟩,
   ⟨c.base+799,2,none,none⟩]

def otherKindEvents (c : Call) : List Observation :=
  [⟨c.base+844,4,none,none⟩,
   ⟨c.base+848,2,none,none⟩]

def noPeerEvents (c : Call) : List Observation :=
  [⟨c.base+854,4,none,none⟩,
   ⟨c.base+858,2,none,none⟩]

def afterFinishEvents (c : Call) : List Observation :=
  [⟨c.base+940,2,none,none⟩]


end Libp2p.MplexFrame.X86_64
