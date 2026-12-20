import Models.RpcPartialRISCV64Entry
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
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

def getConfigEvents (c : Call) : List Observation :=
  [event c.base 6 (some ((c.a.state+1216),8))]

def peerAddressEvents (c : Call) : List Observation :=
  [event c.base 8 (some ((c.a.input),8)),
   event c.base 9 (some ((c.a.state+1328),8)),
   event c.base 10,
   event c.base 11,
   event c.base 12,
   event c.base 13,
   event c.base 14]

def peerMaskEvents (c : Call) : List Observation :=
  [event c.base 15 (some ((c.a.peer+72),8)),
   event c.base 16]

def rememberPeerEvents (c : Call) : List Observation :=
  [event c.base 18 (some ((c.a.peer),8)),
   event c.base 19,
   event c.base 20,
   event c.base 21 (some ((c.frame+48),8)),
   event c.base 22 (some ((c.a.input+8),8)),
   event c.base 23 (some ((c.frame+56),8)),
   event c.base 24 (some ((c.a.input+16),8)),
   event c.base 25 (some ((c.frame+64),8))]

def emptyFieldsEvents (c : Call) : List Observation :=
  [event c.base 26,
   event c.base 27 (some ((c.frame+72),8)),
   event c.base 28 (some ((c.frame+80),8)),
   event c.base 29 (some ((c.frame+88),8)),
   event c.base 30 (some ((c.frame+96),8)),
   event c.base 31 (some ((c.frame+104),8)),
   event c.base 32 (some ((c.frame+112),8)),
   event c.base 33 (some ((c.frame+120),8)),
   event c.base 34 (some ((c.frame+128),8)),
   event c.base 35 (some ((c.frame+136),8))]

def fieldArgsEvents (c : Call) : List Observation :=
  [event c.base 36 (some ((c.frame+16),8)),
   event c.base 37 (some ((c.frame+56),8)),
   event c.base 38,
   event c.base 39,
   event c.base 40,
   event c.base 41 (some ((c.frame+144),8)),
   event c.base 42 (some ((c.frame+64),8)),
   event c.base 43 (some ((c.frame+152),8)),
   event c.base 44]

def fieldStatusEvents (c : Call) : List Observation :=
  [event c.base 46 (some ((c.frame+144),8))]

def advanceFieldEvents (c : Call) : List Observation :=
  [event c.base 50 (some ((c.frame+56),8)),
   event c.base 51 (some ((c.frame+64),8)),
   event c.base 52 (some ((c.frame+184),8)),
   event c.base 53,
   event c.base 54 (some ((c.frame+64),8)),
   event c.base 55,
   event c.base 56 (some ((c.frame+56),8)),
   event c.base 57 (some ((c.frame+160),8))]

def bytesFieldEvents (c : Call) : List Observation :=
  [event c.base 60 (some ((c.frame+152),8)),
   event c.base 61 (some ((c.frame+168),8)),
   event c.base 62,
   event c.base 63 (some ((c.frame+176),8))]

def captureMetadataEvents (c : Call) : List Observation :=
  [event c.base 72 (some ((c.frame+104),8)),
   event c.base 73 (some ((c.frame+112),8))]

def captureTopicEvents (c : Call) : List Observation :=
  [event c.base 75 (some ((c.frame+120),8)),
   event c.base 76 (some ((c.frame+128),8))]

def captureGroupEvents (c : Call) : List Observation :=
  [event c.base 78 (some ((c.frame+72),8)),
   event c.base 79 (some ((c.frame+80),8))]

def captureMessageEvents (c : Call) : List Observation :=
  [event c.base 81 (some ((c.frame+88),8)),
   event c.base 82 (some ((c.frame+96),8))]

def getGroupEvents (c : Call) : List Observation :=
  [event c.base 84 (some ((c.frame+72),8))]

def getSizeEvents (c : Call) : List Observation :=
  [event c.base 86 (some ((c.frame+128),8))]

def startTopicEvents (c : Call) : List Observation :=
  [event c.base 90 (some ((c.frame+16),8)),
   event c.base 91 (some ((c.frame+120),8)),
   event c.base 92,
   event c.base 93,
   event c.base 94 (some ((c.frame+192),8))]

def hashArgsEvents (c : Call) : List Observation :=
  [event c.base 101,
   event c.base 102,
   event c.base 103]

def findArgsEvents (c : Call) : List Observation :=
  [event c.base 105 (some ((c.frame+16),8)),
   event c.base 106,
   event c.base 107]

def getIndexEvents (c : Call) : List Observation :=
  [event c.base 109 (some ((c.frame+464),8))]

def subscriptionEvents (c : Call) : List Observation :=
  [event c.base 112 (some ((c.frame+16),8)),
   event c.base 113 (some ((c.frame+24),8)),
   event c.base 114 (some ((c.a.input),8)),
   event c.base 115 (some ((c.a.state+1352),8)),
   event c.base 116,
   event c.base 117,
   event c.base 118,
   event c.base 119 (some ((c.a.state+1360),8)),
   event c.base 120,
   event c.base 121]

def saveFlagsEvents (c : Call) (ix : Nat) : List Observation :=
  [event c.base 122 (some (((c.a.sub ix)),8)),
   event c.base 123,
   event c.base 124,
   event c.base 125 (some ((c.frame+136),8))]

def topicRowEvents (c : Call) : List Observation :=
  [event c.base 126,
   event c.base 127,
   event c.base 128 (some ((c.a.state+1344),8)),
   event c.base 129,
   event c.base 130]

def topicMaskEvents (c : Call) (ix : Nat) : List Observation :=
  [event c.base 131 (some (((c.a.topic ix)+8),8)),
   event c.base 132]

def discardEvents (c : Call) : List Observation :=
  [event c.base 134,
   event c.base 135 (some ((c.frame+96),8))]

def remainingEvents (c : Call) : List Observation :=
  [event c.base 136 (some ((c.frame+112),8)),
   event c.base 137 (some ((c.frame+96),8)),
   event c.base 138]

def actionArgsEvents (c : Call) : List Observation :=
  [event c.base 140 (some ((c.frame+32),8)),
   event c.base 141 (some ((c.a.actions+8),8)),
   event c.base 142 (some ((c.a.actions+16),8)),
   event c.base 143,
   event c.base 144,
   event c.base 145 (some ((c.frame+488),8)),
   event c.base 146 (some ((c.frame+128),8)),
   event c.base 147,
   event c.base 148,
   event c.base 149 (some ((c.frame+472),8)),
   event c.base 150,
   event c.base 151 (some ((c.frame+480),8)),
   event c.base 152]

def firstWordsEvents (c : Call) : List Observation :=
  [event c.base 155 (some ((c.frame+488),8)),
   event c.base 156 (some ((c.frame+48),8)),
   event c.base 157 (some ((c.a.dest+16),8)),
   event c.base 158 (some ((c.frame+136),8)),
   event c.base 159 (some ((c.a.dest+24),8)),
   event c.base 160 (some ((c.frame+128),8)),
   event c.base 161 (some ((c.a.dest+32),8))]

def groupWordsEvents (c : Call) : List Observation :=
  [event c.base 162 (some ((c.frame+72),8)),
   event c.base 163 (some ((c.a.dest+40),8)),
   event c.base 164 (some ((c.frame+80),8)),
   event c.base 165 (some ((c.a.dest+48),8)),
   event c.base 166 (some ((c.frame+112),8)),
   event c.base 167 (some ((c.a.dest+64),8))]

def metadataOffsetEvents (c : Call) : List Observation :=
  [event c.base 169 (some ((c.frame+104),8)),
   event c.base 170 (some ((c.a.dest+56),8))]

def messageSizeEvents (c : Call) : List Observation :=
  [event c.base 171 (some ((c.frame+96),8)),
   event c.base 172 (some ((c.a.dest+80),8))]

def messageOffsetEvents (c : Call) : List Observation :=
  [event c.base 174 (some ((c.frame+88),8)),
   event c.base 175 (some ((c.a.dest+72),8))]

def startNameEvents (c : Call) : List Observation :=
  [event c.base 176,
   event c.base 177,
   event c.base 178,
   event c.base 179 (some ((c.frame+128),8))]

def oneEvents (c : Call) : List Observation :=
  [event c.base 186]

def zeroResultEvents (c : Call) : List Observation :=
  [event c.base 188]

def saveOutcomeEvents (c : Call) : List Observation :=
  [event c.base 189 (some ((c.frame+40),8)),
   event c.base 190 (some ((c.a.retained),8))]

def stageOneEvents (c : Call) (x y : Word) : List Observation :=
  [event c.base 95 (some ((x),1)),
   event c.base 96 (some ((y),1))]

def publishOneEvents (c : Call) (x y : Word) : List Observation :=
  [event c.base 180 (some ((x),1)),
   event c.base 181 (some ((y),1))]

def stageIncEvents (c : Call) : List Observation :=
  [event c.base 97,
   event c.base 98,
   event c.base 99]

def publishIncEvents (c : Call) : List Observation :=
  [event c.base 182,
   event c.base 183,
   event c.base 184]

def disabledEvents (c : Call) : List Observation :=
  [event c.base 7]

def unsupportedEvents (c : Call) : List Observation :=
  [event c.base 17]

def parsedEvents (c : Call) : List Observation :=
  [event c.base 47]

def malformedEvents (c : Call) : List Observation :=
  [event c.base 48,
   event c.base 49]

def scalarEvents (c : Call) : List Observation :=
  [event c.base 58,
   event c.base 59]

def isTopicEvents (c : Call) : List Observation :=
  [event c.base 64,
   event c.base 65]

def isGroupEvents (c : Call) : List Observation :=
  [event c.base 66,
   event c.base 67]

def isMessageEvents (c : Call) : List Observation :=
  [event c.base 68,
   event c.base 69]

def unknownEvents (c : Call) : List Observation :=
  [event c.base 70,
   event c.base 71]

def metadataDoneEvents (c : Call) : List Observation :=
  [event c.base 74]

def topicDoneEvents (c : Call) : List Observation :=
  [event c.base 77]

def groupDoneEvents (c : Call) : List Observation :=
  [event c.base 80]

def messageDoneEvents (c : Call) : List Observation :=
  [event c.base 83]

def absentGroupEvents (c : Call) : List Observation :=
  [event c.base 85]

def emptyTopicEvents (c : Call) : List Observation :=
  [event c.base 87]

def longTopicEvents (c : Call) : List Observation :=
  [event c.base 88,
   event c.base 89]

def stageMoreEvents (c : Call) : List Observation :=
  [event c.base 100]

def missingEvents (c : Call) : List Observation :=
  [event c.base 110,
   event c.base 111]

def wantedEvents (c : Call) : List Observation :=
  [event c.base 133]

def nothingLeftEvents (c : Call) : List Observation :=
  [event c.base 139]

def overflowEvents (c : Call) : List Observation :=
  [event c.base 154]

def emptyMetadataEvents (c : Call) : List Observation :=
  [event c.base 168]

def emptyMessageEvents (c : Call) : List Observation :=
  [event c.base 173]

def publishMoreEvents (c : Call) : List Observation :=
  [event c.base 185]

def acceptedEvents (c : Call) : List Observation :=
  [event c.base 187]

def stageBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => stageOneEvents c x y ++ stageIncEvents c ++ stageMoreEvents c ++
      stageBytesEvents c (x+1) (y+1) k

def publishBytesEvents (c : Call) (x y : Word) : Nat → List Observation
  | 0 => []
  | k+1 => publishOneEvents c x y ++ publishIncEvents c ++ publishMoreEvents c ++
      publishBytesEvents c (x+1) (y+1) k


end Libp2p.RpcPartial.RISCV64
