import Models.RpcSubX86_64Entry

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,7,none,none⟩,
   ⟨c.base+7,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+12,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+17,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+22,5,none,some ((c.frame+40),8)⟩]

def peerAddressEvents (c : Call) : List Observation :=
  [⟨c.base+27,3,some ((c.a.input),8),none⟩,
   ⟨c.base+30,7,some ((c.a.state+1328),8),none⟩,
   ⟨c.base+37,3,none,none⟩,
   ⟨c.base+40,3,none,none⟩,
   ⟨c.base+43,7,none,none⟩,
   ⟨c.base+50,4,none,none⟩,
   ⟨c.base+54,3,none,none⟩]

def rememberPeerEvents (c : Call) : List Observation :=
  [⟨c.base+57,3,some ((c.a.peer),8),none⟩,
   ⟨c.base+60,4,none,none⟩,
   ⟨c.base+64,3,none,none⟩,
   ⟨c.base+67,5,none,some ((c.frame+48),8)⟩,
   ⟨c.base+72,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+76,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+81,4,some ((c.a.input+16),8),none⟩,
   ⟨c.base+85,5,none,some ((c.frame+64),8)⟩]

def emptyFieldsEvents (c : Call) : List Observation :=
  [⟨c.base+90,7,none,none⟩,
   ⟨c.base+97,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+102,5,none,some ((c.frame+80),8)⟩,
   ⟨c.base+107,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+112,8,none,some ((c.frame+128),8)⟩]

def fieldArgsEvents (c : Call) : List Observation :=
  [⟨c.base+120,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+125,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+130,3,none,none⟩,
   ⟨c.base+133,4,none,none⟩,
   ⟨c.base+137,4,none,none⟩,
   ⟨c.base+141,8,none,some ((c.frame+144),8)⟩,
   ⟨c.base+149,5,some ((c.frame+64),8),none⟩,
   ⟨c.base+154,8,none,some ((c.frame+152),8)⟩,
   ⟨c.base+162,8,none,none⟩]

def fieldStatusEvents (c : Call) : List Observation :=
  [⟨c.base+175,8,some ((c.frame+144),8),none⟩]

def advanceFieldEvents (c : Call) : List Observation :=
  [⟨c.base+203,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+208,5,some ((c.frame+64),8),none⟩,
   ⟨c.base+213,8,some ((c.frame+184),8),none⟩,
   ⟨c.base+221,3,none,none⟩,
   ⟨c.base+224,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+229,3,none,none⟩,
   ⟨c.base+232,5,none,some ((c.frame+56),8)⟩]

def fieldDataEvents (c : Call) : List Observation :=
  [⟨c.base+237,8,some ((c.frame+152),8),none⟩,
   ⟨c.base+245,8,some ((c.frame+160),8),none⟩,
   ⟨c.base+253,8,some ((c.frame+168),8),none⟩]

def captureTopicEvents (c : Call) : List Observation :=
  [⟨c.base+277,3,none,none⟩,
   ⟨c.base+280,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+285,8,some ((c.frame+176),8),none⟩,
   ⟨c.base+293,8,none,some ((c.frame+128),8)⟩]

def setTrueEvents (c : Call) : List Observation :=
  [⟨c.base+328,7,none,none⟩]

def captureSubEvents (c : Call) : List Observation :=
  [⟨c.base+335,5,none,some ((c.frame+72),8)⟩]

def captureRequestEvents (c : Call) : List Observation :=
  [⟨c.base+361,7,none,none⟩,
   ⟨c.base+368,5,none,some ((c.frame+80),8)⟩]

def captureSupportEvents (c : Call) : List Observation :=
  [⟨c.base+388,5,some ((c.frame+80),8),none⟩,
   ⟨c.base+393,4,none,none⟩,
   ⟨c.base+397,5,none,some ((c.frame+80),8)⟩]

def getSizeEvents (c : Call) : List Observation :=
  [⟨c.base+407,8,some ((c.frame+128),8),none⟩]

def startTopicEvents (c : Call) : List Observation :=
  [⟨c.base+438,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+443,5,some ((c.frame+120),8),none⟩,
   ⟨c.base+448,3,none,none⟩,
   ⟨c.base+451,8,none,none⟩,
   ⟨c.base+459,8,none,some ((c.frame+192),8)⟩]

def hashArgsEvents (c : Call) : List Observation :=
  [⟨c.base+492,8,none,none⟩,
   ⟨c.base+500,8,none,none⟩,
   ⟨c.base+508,8,none,none⟩]

def findArgsEvents (c : Call) : List Observation :=
  [⟨c.base+521,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+526,8,none,none⟩,
   ⟨c.base+534,8,none,none⟩]

def getIndexEvents (c : Call) : List Observation :=
  [⟨c.base+547,8,some ((c.frame+464),8),none⟩]

def subscriptionEvents (c : Call) : List Observation :=
  [⟨c.base+641,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+646,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+651,3,some ((c.a.input),8),none⟩,
   ⟨c.base+654,7,some ((c.a.state+1352),8),none⟩,
   ⟨c.base+661,4,none,none⟩,
   ⟨c.base+665,3,none,none⟩,
   ⟨c.base+668,4,none,none⟩,
   ⟨c.base+672,7,some ((c.a.state+1360),8),none⟩,
   ⟨c.base+679,3,none,none⟩,
   ⟨c.base+682,3,none,none⟩,
   ⟨c.base+685,5,none,some ((c.frame+96),8)⟩]

def topicRowEvents (c : Call) : List Observation :=
  [⟨c.base+690,7,none,none⟩,
   ⟨c.base+697,4,none,none⟩,
   ⟨c.base+701,7,some ((c.a.state+1344),8),none⟩,
   ⟨c.base+708,3,none,none⟩,
   ⟨c.base+711,3,none,none⟩,
   ⟨c.base+714,5,none,some ((c.frame+104),8)⟩]

def subscribedEvents (c : Call) (ix : Nat) : List Observation :=
  [⟨c.base+719,3,some (((c.a.sub ix)),8),none⟩,
   ⟨c.base+722,4,none,none⟩,
   ⟨c.base+726,5,some ((c.frame+72),8),none⟩]

def notifyArgsEvents (c : Call) : List Observation :=
  [⟨c.base+751,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+756,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+761,8,none,none⟩,
   ⟨c.base+769,5,none,none⟩]

def getSubscriptionEvents (c : Call) : List Observation :=
  [⟨c.base+561,5,some ((c.frame+72),8),none⟩]

def freeArgsEvents (c : Call) : List Observation :=
  [⟨c.base+576,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+581,7,some ((c.a.state+1344),8),none⟩,
   ⟨c.base+588,3,none,none⟩,
   ⟨c.base+591,7,some ((c.a.state+1352),8),none⟩,
   ⟨c.base+598,7,none,none⟩]

def checkRowEvents (c : Call) (ix : Nat) : List Observation :=
  [⟨c.base+615,3,some (((c.a.topic ix)),8),none⟩]

def advanceRowEvents (c : Call) : List Observation :=
  [⟨c.base+624,7,none,none⟩,
   ⟨c.base+631,4,none,none⟩,
   ⟨c.base+635,4,none,none⟩]

def stageOneEvents (c : Call) (x y : Word) : List Observation :=
  [⟨c.base+467,4,some ((x),1),none⟩,
   ⟨c.base+471,3,none,some ((y),1)⟩]

def publishOneEvents (c : Call) (x y : Word) : List Observation :=
  [⟨c.base+926,4,some ((x),1),none⟩,
   ⟨c.base+930,3,none,some ((y),1)⟩]

def stageIncEvents (c : Call) : List Observation :=
  [⟨c.base+474,4,none,none⟩,
   ⟨c.base+478,4,none,none⟩,
   ⟨c.base+482,4,none,none⟩]

def publishIncEvents (c : Call) : List Observation :=
  [⟨c.base+933,4,none,none⟩,
   ⟨c.base+937,4,none,none⟩,
   ⟨c.base+941,4,none,none⟩]

def parsedEvents (c : Call) : List Observation :=
  [⟨c.base+183,4,none,none⟩,
   ⟨c.base+187,6,none,none⟩]

def malformedEvents (c : Call) : List Observation :=
  [⟨c.base+193,4,none,none⟩,
   ⟨c.base+197,6,none,none⟩]

def optionsEvents (c : Call) : List Observation :=
  [⟨c.base+261,4,none,none⟩,
   ⟨c.base+265,2,none,none⟩]

def wrongWireEvents (c : Call) : List Observation :=
  [⟨c.base+267,4,none,none⟩,
   ⟨c.base+271,6,none,none⟩]

def topicDoneEvents (c : Call) : List Observation :=
  [⟨c.base+301,5,none,none⟩]

def nonScalarEvents (c : Call) : List Observation :=
  [⟨c.base+306,4,none,none⟩,
   ⟨c.base+310,6,none,none⟩]

def partialOptionEvents (c : Call) : List Observation :=
  [⟨c.base+316,4,none,none⟩,
   ⟨c.base+320,2,none,none⟩]

def cancelEvents (c : Call) : List Observation :=
  [⟨c.base+322,4,none,none⟩,
   ⟨c.base+326,2,none,none⟩]

def subDoneEvents (c : Call) : List Observation :=
  [⟨c.base+340,5,none,none⟩]

def noOptionEvents (c : Call) : List Observation :=
  [⟨c.base+345,4,none,none⟩,
   ⟨c.base+349,6,none,none⟩]

def notRequestEvents (c : Call) : List Observation :=
  [⟨c.base+355,4,none,none⟩,
   ⟨c.base+359,2,none,none⟩]

def requestDoneEvents (c : Call) : List Observation :=
  [⟨c.base+373,5,none,none⟩]

def otherEvents (c : Call) : List Observation :=
  [⟨c.base+378,4,none,none⟩,
   ⟨c.base+382,6,none,none⟩]

def supportDoneEvents (c : Call) : List Observation :=
  [⟨c.base+402,5,none,none⟩]

def emptyTopicEvents (c : Call) : List Observation :=
  [⟨c.base+415,4,none,none⟩,
   ⟨c.base+419,6,none,none⟩]

def longTopicEvents (c : Call) : List Observation :=
  [⟨c.base+425,7,none,none⟩,
   ⟨c.base+432,6,none,none⟩]

def stageMoreEvents (c : Call) : List Observation :=
  [⟨c.base+486,4,none,none⟩,
   ⟨c.base+490,2,none,none⟩]

def foundEvents (c : Call) : List Observation :=
  [⟨c.base+555,4,none,none⟩,
   ⟨c.base+559,2,none,none⟩]

def missingEvents (c : Call) : List Observation :=
  [⟨c.base+566,4,none,none⟩,
   ⟨c.base+570,6,none,none⟩]

def fullEvents (c : Call) : List Observation :=
  [⟨c.base+605,4,none,none⟩,
   ⟨c.base+609,6,none,none⟩]

def vacantEvents (c : Call) : List Observation :=
  [⟨c.base+618,4,none,none⟩,
   ⟨c.base+622,2,none,none⟩]

def nextSlotEvents (c : Call) : List Observation :=
  [⟨c.base+639,2,none,none⟩]

def transitionEvents (c : Call) : List Observation :=
  [⟨c.base+731,3,none,none⟩,
   ⟨c.base+734,2,none,none⟩]

def inactiveEvents (c : Call) : List Observation :=
  [⟨c.base+736,4,none,none⟩,
   ⟨c.base+740,6,none,none⟩]

def refreshEvents (c : Call) : List Observation :=
  [⟨c.base+746,5,none,none⟩]

def overflowEvents (c : Call) : List Observation :=
  [⟨c.base+779,4,none,none⟩,
   ⟨c.base+783,6,none,none⟩]

def publishMoreEvents (c : Call) : List Observation :=
  [⟨c.base+945,4,none,none⟩,
   ⟨c.base+949,2,none,none⟩]

def departureEvents (c : Call) : List Observation :=
  [⟨c.base+794,4,none,none⟩,
   ⟨c.base+798,6,none,none⟩]

def existingEvents (c : Call) : List Observation :=
  [⟨c.base+812,4,none,none⟩,
   ⟨c.base+816,6,none,none⟩]

def clearMoreEvents (c : Call) : List Observation :=
  [⟨c.base+897,4,none,none⟩,
   ⟨c.base+901,2,none,none⟩]

def updatedEvents (c : Call) : List Observation :=
  [⟨c.base+1001,5,none,none⟩]

def offMeshEvents (c : Call) : List Observation :=
  [⟨c.base+1018,4,none,none⟩,
   ⟨c.base+1022,2,none,none⟩]

def keepRowEvents (c : Call) : List Observation :=
  [⟨c.base+1137,4,none,none⟩,
   ⟨c.base+1141,2,none,none⟩]

def stageBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => stageOneEvents c x y ++ stageIncEvents c ++ stageMoreEvents c ++
      stageBytesEvents c (x+1) (y+1) k

def publishBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => publishOneEvents c x y ++ publishIncEvents c ++ publishMoreEvents c ++
      publishBytesEvents c (x+1) (y+1) k


end Libp2p.RpcSub.X86_64
