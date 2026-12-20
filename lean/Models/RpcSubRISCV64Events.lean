import Models.RpcSubRISCV64Entry
noncomputable section

namespace Libp2p.RpcSub.RISCV64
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
   event c.base 24 (some ((c.frame+120),8)),
   event c.base 25 (some ((c.frame+128),8))]

def fieldArgsEvents (c : Call) : List Observation :=
  [event c.base 26 (some ((c.frame+16),8)),
   event c.base 27 (some ((c.frame+56),8)),
   event c.base 28,
   event c.base 29,
   event c.base 30,
   event c.base 31 (some ((c.frame+144),8)),
   event c.base 32 (some ((c.frame+64),8)),
   event c.base 33 (some ((c.frame+152),8)),
   event c.base 34]

def fieldStatusEvents (c : Call) : List Observation :=
  [event c.base 36 (some ((c.frame+144),8))]

def advanceFieldEvents (c : Call) : List Observation :=
  [event c.base 40 (some ((c.frame+56),8)),
   event c.base 41 (some ((c.frame+64),8)),
   event c.base 42 (some ((c.frame+184),8)),
   event c.base 43,
   event c.base 44 (some ((c.frame+64),8)),
   event c.base 45,
   event c.base 46 (some ((c.frame+56),8))]

def fieldDataEvents (c : Call) : List Observation :=
  [event c.base 47 (some ((c.frame+152),8)),
   event c.base 48 (some ((c.frame+160),8)),
   event c.base 49 (some ((c.frame+168),8))]

def captureTopicEvents (c : Call) : List Observation :=
  [event c.base 54,
   event c.base 55 (some ((c.frame+120),8)),
   event c.base 56 (some ((c.frame+176),8)),
   event c.base 57 (some ((c.frame+128),8))]

def setTrueEvents (c : Call) : List Observation :=
  [event c.base 63]

def captureSubEvents (c : Call) : List Observation :=
  [event c.base 64 (some ((c.frame+72),8))]

def captureRequestEvents (c : Call) : List Observation :=
  [event c.base 69,
   event c.base 70 (some ((c.frame+80),8))]

def captureSupportEvents (c : Call) : List Observation :=
  [event c.base 74 (some ((c.frame+80),8)),
   event c.base 75,
   event c.base 76 (some ((c.frame+80),8))]

def getSizeEvents (c : Call) : List Observation :=
  [event c.base 78 (some ((c.frame+128),8))]

def startTopicEvents (c : Call) : List Observation :=
  [event c.base 82 (some ((c.frame+16),8)),
   event c.base 83 (some ((c.frame+120),8)),
   event c.base 84,
   event c.base 85,
   event c.base 86 (some ((c.frame+192),8))]

def hashArgsEvents (c : Call) : List Observation :=
  [event c.base 93,
   event c.base 94,
   event c.base 95]

def findArgsEvents (c : Call) : List Observation :=
  [event c.base 97 (some ((c.frame+16),8)),
   event c.base 98,
   event c.base 99]

def getIndexEvents (c : Call) : List Observation :=
  [event c.base 101 (some ((c.frame+464),8))]

def subscriptionEvents (c : Call) : List Observation :=
  [event c.base 118 (some ((c.frame+16),8)),
   event c.base 119 (some ((c.frame+24),8)),
   event c.base 120 (some ((c.a.input),8)),
   event c.base 121 (some ((c.a.state+1352),8)),
   event c.base 122,
   event c.base 123,
   event c.base 124,
   event c.base 125 (some ((c.a.state+1360),8)),
   event c.base 126,
   event c.base 127,
   event c.base 128 (some ((c.frame+96),8))]

def topicRowEvents (c : Call) : List Observation :=
  [event c.base 129,
   event c.base 130,
   event c.base 131 (some ((c.a.state+1344),8)),
   event c.base 132,
   event c.base 133,
   event c.base 134 (some ((c.frame+104),8))]

def subscribedEvents (c : Call) (ix : Nat) : List Observation :=
  [event c.base 135 (some (((c.a.sub ix)),8)),
   event c.base 136,
   event c.base 137 (some ((c.frame+72),8))]

def notifyArgsEvents (c : Call) : List Observation :=
  [event c.base 141 (some ((c.frame+56),8)),
   event c.base 142 (some ((c.frame+32),8)),
   event c.base 143,
   event c.base 144]

def getSubscriptionEvents (c : Call) : List Observation :=
  [event c.base 104 (some ((c.frame+72),8))]

def freeArgsEvents (c : Call) : List Observation :=
  [event c.base 106 (some ((c.frame+16),8)),
   event c.base 107 (some ((c.a.state+1344),8)),
   event c.base 108,
   event c.base 109 (some ((c.a.state+1352),8)),
   event c.base 110]

def checkRowEvents (c : Call) (ix : Nat) : List Observation :=
  [event c.base 112 (some (((c.a.topic ix)),8))]

def advanceRowEvents (c : Call) : List Observation :=
  [event c.base 114,
   event c.base 115,
   event c.base 116]

def stageOneEvents (c : Call) (x y : Word) : List Observation :=
  [event c.base 87 (some ((x),1)),
   event c.base 88 (some ((y),1))]

def publishOneEvents (c : Call) (x y : Word) : List Observation :=
  [event c.base 172 (some ((x),1)),
   event c.base 173 (some ((y),1))]

def stageIncEvents (c : Call) : List Observation :=
  [event c.base 89,
   event c.base 90,
   event c.base 91]

def publishIncEvents (c : Call) : List Observation :=
  [event c.base 174,
   event c.base 175,
   event c.base 176]

def parsedEvents (c : Call) : List Observation :=
  [event c.base 37]

def malformedEvents (c : Call) : List Observation :=
  [event c.base 38,
   event c.base 39]

def optionsEvents (c : Call) : List Observation :=
  [event c.base 50,
   event c.base 51]

def wrongWireEvents (c : Call) : List Observation :=
  [event c.base 52,
   event c.base 53]

def topicDoneEvents (c : Call) : List Observation :=
  [event c.base 58]

def nonScalarEvents (c : Call) : List Observation :=
  [event c.base 59]

def partialOptionEvents (c : Call) : List Observation :=
  [event c.base 60,
   event c.base 61]

def cancelEvents (c : Call) : List Observation :=
  [event c.base 62]

def subDoneEvents (c : Call) : List Observation :=
  [event c.base 65]

def noOptionEvents (c : Call) : List Observation :=
  [event c.base 66]

def notRequestEvents (c : Call) : List Observation :=
  [event c.base 67,
   event c.base 68]

def requestDoneEvents (c : Call) : List Observation :=
  [event c.base 71]

def otherEvents (c : Call) : List Observation :=
  [event c.base 72,
   event c.base 73]

def supportDoneEvents (c : Call) : List Observation :=
  [event c.base 77]

def emptyTopicEvents (c : Call) : List Observation :=
  [event c.base 79]

def longTopicEvents (c : Call) : List Observation :=
  [event c.base 80,
   event c.base 81]

def stageMoreEvents (c : Call) : List Observation :=
  [event c.base 92]

def foundEvents (c : Call) : List Observation :=
  [event c.base 102,
   event c.base 103]

def missingEvents (c : Call) : List Observation :=
  [event c.base 105]

def fullEvents (c : Call) : List Observation :=
  [event c.base 111]

def vacantEvents (c : Call) : List Observation :=
  [event c.base 113]

def nextSlotEvents (c : Call) : List Observation :=
  [event c.base 117]

def transitionEvents (c : Call) : List Observation :=
  [event c.base 138]

def inactiveEvents (c : Call) : List Observation :=
  [event c.base 139]

def refreshEvents (c : Call) : List Observation :=
  [event c.base 140]

def overflowEvents (c : Call) : List Observation :=
  [event c.base 146]

def publishMoreEvents (c : Call) : List Observation :=
  [event c.base 177]

def departureEvents (c : Call) : List Observation :=
  [event c.base 148]

def existingEvents (c : Call) : List Observation :=
  [event c.base 150,
   event c.base 151]

def clearMoreEvents (c : Call) : List Observation :=
  [event c.base 167]

def updatedEvents (c : Call) : List Observation :=
  [event c.base 189]

def offMeshEvents (c : Call) : List Observation :=
  [event c.base 193]

def keepRowEvents (c : Call) : List Observation :=
  [event c.base 229]

def stageBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => stageOneEvents c x y ++ stageIncEvents c ++ stageMoreEvents c ++
      stageBytesEvents c (x+1) (y+1) k

def publishBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => publishOneEvents c x y ++ publishIncEvents c ++ publishMoreEvents c ++
      publishBytesEvents c (x+1) (y+1) k


end Libp2p.RpcSub.RISCV64
