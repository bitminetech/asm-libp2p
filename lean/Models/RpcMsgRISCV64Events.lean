import Models.RpcMsgRISCV64Entry
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def leadEvents (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some ((c.frame+8),8)),
   event c.base 2 (some ((c.frame+16),8)),
   event c.base 3 (some ((c.frame+24),8)),
   event c.base 4 (some ((c.frame+32),8)),
   event c.base 5 (some ((c.frame+40),8))]

def peerAddressEvents (c : Call) : List Observation :=
  [event c.base 6 (some ((c.a.input),8)),
   event c.base 7 (some ((c.a.state+1328),8)),
   event c.base 8,
   event c.base 9,
   event c.base 10,
   event c.base 11,
   event c.base 12]

def rememberPeerEvents (c : Call) : List Observation :=
  [event c.base 13 (some ((c.a.peer),8)),
   event c.base 14,
   event c.base 15,
   event c.base 16 (some ((c.frame+48),8)),
   event c.base 17 (some ((c.a.input+8),8)),
   event c.base 18 (some ((c.frame+56),8)),
   event c.base 19 (some ((c.a.input+16),8)),
   event c.base 20 (some ((c.frame+64),8))]

def emptyFieldsEvents (c : Call) : List Observation :=
  [event c.base 21,
   event c.base 22 (some ((c.frame+72),8)),
   event c.base 23 (some ((c.frame+80),8)),
   event c.base 24 (some ((c.frame+88),8)),
   event c.base 25 (some ((c.frame+120),8)),
   event c.base 26 (some ((c.frame+128),8))]

def fieldArgsEvents (c : Call) : List Observation :=
  [event c.base 27 (some ((c.frame+16),8)),
   event c.base 28 (some ((c.frame+56),8)),
   event c.base 29,
   event c.base 30,
   event c.base 31,
   event c.base 32 (some ((c.frame+144),8)),
   event c.base 33 (some ((c.frame+64),8)),
   event c.base 34 (some ((c.frame+152),8)),
   event c.base 35]

def fieldStatusEvents (c : Call) : List Observation :=
  [event c.base 37 (some ((c.frame+144),8))]

def advanceFieldEvents (c : Call) : List Observation :=
  [event c.base 41 (some ((c.frame+56),8)),
   event c.base 42 (some ((c.frame+64),8)),
   event c.base 43 (some ((c.frame+184),8)),
   event c.base 44,
   event c.base 45 (some ((c.frame+64),8)),
   event c.base 46,
   event c.base 47 (some ((c.frame+56),8))]

def fieldDataEvents (c : Call) : List Observation :=
  [event c.base 48 (some ((c.frame+152),8)),
   event c.base 49 (some ((c.frame+160),8)),
   event c.base 50 (some ((c.frame+168),8))]

def captureTopicEvents (c : Call) : List Observation :=
  [event c.base 55,
   event c.base 56 (some ((c.frame+120),8)),
   event c.base 57 (some ((c.frame+176),8)),
   event c.base 58 (some ((c.frame+128),8))]

def captureDataEvents (c : Call) : List Observation :=
  [event c.base 64,
   event c.base 65 (some ((c.frame+72),8)),
   event c.base 66 (some ((c.frame+176),8)),
   event c.base 67 (some ((c.frame+80),8))]

def markSigningEvents (c : Call) : List Observation :=
  [event c.base 71,
   event c.base 72 (some ((c.frame+88),8))]

def getSizeEvents (c : Call) : List Observation :=
  [event c.base 74 (some ((c.frame+128),8))]

def startTopicEvents (c : Call) : List Observation :=
  [event c.base 78 (some ((c.frame+16),8)),
   event c.base 79 (some ((c.frame+120),8)),
   event c.base 80,
   event c.base 81,
   event c.base 82 (some ((c.frame+192),8))]

def hashArgsEvents (c : Call) : List Observation :=
  [event c.base 89,
   event c.base 90,
   event c.base 91]

def findArgsEvents (c : Call) : List Observation :=
  [event c.base 93 (some ((c.frame+16),8)),
   event c.base 94,
   event c.base 95]

def getIndexEvents (c : Call) : List Observation :=
  [event c.base 97 (some ((c.frame+464),8))]

def stageOneEvents (c : Call) (x y : Word) : List Observation :=
  [event c.base 83 (some ((x),1)),
   event c.base 84 (some ((y),1))]

def copyDataOneEvents (c : Call) (x y : Word) : List Observation :=
  [event c.base 184 (some ((x),1)),
   event c.base 185 (some ((y),1))]

def publishOneEvents (c : Call) (x y : Word) : List Observation :=
  [event c.base 242 (some ((x),1)),
   event c.base 243 (some ((y),1))]

def stageIncEvents (c : Call) : List Observation :=
  [event c.base 85,
   event c.base 86,
   event c.base 87]

def copyDataIncEvents (c : Call) : List Observation :=
  [event c.base 186,
   event c.base 187,
   event c.base 188]

def publishIncEvents (c : Call) : List Observation :=
  [event c.base 244,
   event c.base 245,
   event c.base 246]

def parsedEvents (c : Call) : List Observation :=
  [event c.base 38]

def malformedEvents (c : Call) : List Observation :=
  [event c.base 39,
   event c.base 40]

def optionsEvents (c : Call) : List Observation :=
  [event c.base 51,
   event c.base 52]

def wrongWireEvents (c : Call) : List Observation :=
  [event c.base 53,
   event c.base 54]

def topicDoneEvents (c : Call) : List Observation :=
  [event c.base 59]

def signingEvents (c : Call) : List Observation :=
  [event c.base 60,
   event c.base 61]

def wrongDataEvents (c : Call) : List Observation :=
  [event c.base 62,
   event c.base 63]

def dataDoneEvents (c : Call) : List Observation :=
  [event c.base 68]

def extensionEvents (c : Call) : List Observation :=
  [event c.base 69,
   event c.base 70]

def signDoneEvents (c : Call) : List Observation :=
  [event c.base 73]

def emptyTopicEvents (c : Call) : List Observation :=
  [event c.base 75]

def longTopicEvents (c : Call) : List Observation :=
  [event c.base 76,
   event c.base 77]

def stageMoreEvents (c : Call) : List Observation :=
  [event c.base 88]

def missingEvents (c : Call) : List Observation :=
  [event c.base 98,
   event c.base 99]

def inactiveEvents (c : Call) : List Observation :=
  [event c.base 108]

def signedFieldEvents (c : Call) : List Observation :=
  [event c.base 110]

def smallDataEvents (c : Call) : List Observation :=
  [event c.base 113]

def rejectedEvents (c : Call) : List Observation :=
  [event c.base 136]

def fullEvents (c : Call) : List Observation :=
  [event c.base 141]

def vacantEvents (c : Call) : List Observation :=
  [event c.base 145]

def nextSlotEvents (c : Call) : List Observation :=
  [event c.base 149]

def enoughEvents (c : Call) : List Observation :=
  [event c.base 165]

def overflowEvents (c : Call) : List Observation :=
  [event c.base 166]

def exhaustedEvents (c : Call) : List Observation :=
  [event c.base 177]

def zeroBytesEvents (c : Call) : List Observation :=
  [event c.base 181]

def copyDataMoreEvents (c : Call) : List Observation :=
  [event c.base 189]

def publishMoreEvents (c : Call) : List Observation :=
  [event c.base 247]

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


end Libp2p.RpcMsg.RISCV64
