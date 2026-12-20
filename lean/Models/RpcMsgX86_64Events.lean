import Models.RpcMsgX86_64Entry

namespace Libp2p.RpcMsg.X86_64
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
   ⟨c.base+107,5,none,some ((c.frame+88),8)⟩,
   ⟨c.base+112,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+117,8,none,some ((c.frame+128),8)⟩]

def fieldArgsEvents (c : Call) : List Observation :=
  [⟨c.base+125,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+130,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+135,3,none,none⟩,
   ⟨c.base+138,4,none,none⟩,
   ⟨c.base+142,4,none,none⟩,
   ⟨c.base+146,8,none,some ((c.frame+144),8)⟩,
   ⟨c.base+154,5,some ((c.frame+64),8),none⟩,
   ⟨c.base+159,8,none,some ((c.frame+152),8)⟩,
   ⟨c.base+167,8,none,none⟩]

def fieldStatusEvents (c : Call) : List Observation :=
  [⟨c.base+180,8,some ((c.frame+144),8),none⟩]

def advanceFieldEvents (c : Call) : List Observation :=
  [⟨c.base+208,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+213,5,some ((c.frame+64),8),none⟩,
   ⟨c.base+218,8,some ((c.frame+184),8),none⟩,
   ⟨c.base+226,3,none,none⟩,
   ⟨c.base+229,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+234,3,none,none⟩,
   ⟨c.base+237,5,none,some ((c.frame+56),8)⟩]

def fieldDataEvents (c : Call) : List Observation :=
  [⟨c.base+242,8,some ((c.frame+152),8),none⟩,
   ⟨c.base+250,8,some ((c.frame+160),8),none⟩,
   ⟨c.base+258,8,some ((c.frame+168),8),none⟩]

def captureTopicEvents (c : Call) : List Observation :=
  [⟨c.base+282,3,none,none⟩,
   ⟨c.base+285,5,none,some ((c.frame+120),8)⟩,
   ⟨c.base+290,8,some ((c.frame+176),8),none⟩,
   ⟨c.base+298,8,none,some ((c.frame+128),8)⟩]

def captureDataEvents (c : Call) : List Observation :=
  [⟨c.base+327,3,none,none⟩,
   ⟨c.base+330,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+335,8,some ((c.frame+176),8),none⟩,
   ⟨c.base+343,5,none,some ((c.frame+80),8)⟩]

def markSigningEvents (c : Call) : List Observation :=
  [⟨c.base+363,7,none,none⟩,
   ⟨c.base+370,5,none,some ((c.frame+88),8)⟩]

def getSizeEvents (c : Call) : List Observation :=
  [⟨c.base+380,8,some ((c.frame+128),8),none⟩]

def startTopicEvents (c : Call) : List Observation :=
  [⟨c.base+411,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+416,5,some ((c.frame+120),8),none⟩,
   ⟨c.base+421,3,none,none⟩,
   ⟨c.base+424,8,none,none⟩,
   ⟨c.base+432,8,none,some ((c.frame+192),8)⟩]

def hashArgsEvents (c : Call) : List Observation :=
  [⟨c.base+465,8,none,none⟩,
   ⟨c.base+473,8,none,none⟩,
   ⟨c.base+481,8,none,none⟩]

def findArgsEvents (c : Call) : List Observation :=
  [⟨c.base+494,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+499,8,none,none⟩,
   ⟨c.base+507,8,none,none⟩]

def getIndexEvents (c : Call) : List Observation :=
  [⟨c.base+520,8,some ((c.frame+464),8),none⟩]

def stageOneEvents (c : Call) (x y : Word) : List Observation :=
  [⟨c.base+440,4,some ((x),1),none⟩,
   ⟨c.base+444,3,none,some ((y),1)⟩]

def copyDataOneEvents (c : Call) (x y : Word) : List Observation :=
  [⟨c.base+904,4,some ((x),1),none⟩,
   ⟨c.base+908,3,none,some ((y),1)⟩]

def publishOneEvents (c : Call) (x y : Word) : List Observation :=
  [⟨c.base+1186,4,some ((x),1),none⟩,
   ⟨c.base+1190,3,none,some ((y),1)⟩]

def stageIncEvents (c : Call) : List Observation :=
  [⟨c.base+447,4,none,none⟩,
   ⟨c.base+451,4,none,none⟩,
   ⟨c.base+455,4,none,none⟩]

def copyDataIncEvents (c : Call) : List Observation :=
  [⟨c.base+911,4,none,none⟩,
   ⟨c.base+915,4,none,none⟩,
   ⟨c.base+919,4,none,none⟩]

def publishIncEvents (c : Call) : List Observation :=
  [⟨c.base+1193,4,none,none⟩,
   ⟨c.base+1197,4,none,none⟩,
   ⟨c.base+1201,4,none,none⟩]

def parsedEvents (c : Call) : List Observation :=
  [⟨c.base+188,4,none,none⟩,
   ⟨c.base+192,6,none,none⟩]

def malformedEvents (c : Call) : List Observation :=
  [⟨c.base+198,4,none,none⟩,
   ⟨c.base+202,6,none,none⟩]

def optionsEvents (c : Call) : List Observation :=
  [⟨c.base+266,4,none,none⟩,
   ⟨c.base+270,2,none,none⟩]

def wrongWireEvents (c : Call) : List Observation :=
  [⟨c.base+272,4,none,none⟩,
   ⟨c.base+276,6,none,none⟩]

def topicDoneEvents (c : Call) : List Observation :=
  [⟨c.base+306,5,none,none⟩]

def signingEvents (c : Call) : List Observation :=
  [⟨c.base+311,4,none,none⟩,
   ⟨c.base+315,2,none,none⟩]

def wrongDataEvents (c : Call) : List Observation :=
  [⟨c.base+317,4,none,none⟩,
   ⟨c.base+321,6,none,none⟩]

def dataDoneEvents (c : Call) : List Observation :=
  [⟨c.base+348,5,none,none⟩]

def extensionEvents (c : Call) : List Observation :=
  [⟨c.base+353,4,none,none⟩,
   ⟨c.base+357,6,none,none⟩]

def signDoneEvents (c : Call) : List Observation :=
  [⟨c.base+375,5,none,none⟩]

def emptyTopicEvents (c : Call) : List Observation :=
  [⟨c.base+388,4,none,none⟩,
   ⟨c.base+392,6,none,none⟩]

def longTopicEvents (c : Call) : List Observation :=
  [⟨c.base+398,7,none,none⟩,
   ⟨c.base+405,6,none,none⟩]

def stageMoreEvents (c : Call) : List Observation :=
  [⟨c.base+459,4,none,none⟩,
   ⟨c.base+463,2,none,none⟩]

def missingEvents (c : Call) : List Observation :=
  [⟨c.base+528,4,none,none⟩,
   ⟨c.base+532,6,none,none⟩]

def inactiveEvents (c : Call) : List Observation :=
  [⟨c.base+575,4,none,none⟩,
   ⟨c.base+579,6,none,none⟩]

def signedFieldEvents (c : Call) : List Observation :=
  [⟨c.base+590,4,none,none⟩,
   ⟨c.base+594,2,none,none⟩]

def smallDataEvents (c : Call) : List Observation :=
  [⟨c.base+608,3,none,none⟩,
   ⟨c.base+611,2,none,none⟩]

def rejectedEvents (c : Call) : List Observation :=
  [⟨c.base+661,5,none,none⟩]

def fullEvents (c : Call) : List Observation :=
  [⟨c.base+690,4,none,none⟩,
   ⟨c.base+694,6,none,none⟩]

def vacantEvents (c : Call) : List Observation :=
  [⟨c.base+710,4,none,none⟩,
   ⟨c.base+714,2,none,none⟩]

def nextSlotEvents (c : Call) : List Observation :=
  [⟨c.base+728,2,none,none⟩]

def enoughEvents (c : Call) : List Observation :=
  [⟨c.base+796,3,none,none⟩,
   ⟨c.base+799,2,none,none⟩]

def overflowEvents (c : Call) : List Observation :=
  [⟨c.base+801,5,none,none⟩]

def exhaustedEvents (c : Call) : List Observation :=
  [⟨c.base+867,4,none,none⟩,
   ⟨c.base+871,6,none,none⟩]

def zeroBytesEvents (c : Call) : List Observation :=
  [⟨c.base+890,4,none,none⟩,
   ⟨c.base+894,2,none,none⟩]

def copyDataMoreEvents (c : Call) : List Observation :=
  [⟨c.base+923,4,none,none⟩,
   ⟨c.base+927,2,none,none⟩]

def publishMoreEvents (c : Call) : List Observation :=
  [⟨c.base+1205,4,none,none⟩,
   ⟨c.base+1209,2,none,none⟩]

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


end Libp2p.RpcMsg.X86_64
