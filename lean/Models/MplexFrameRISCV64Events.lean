import Models.MplexFrameRISCV64Entry
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def leadEvents (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some ((c.frame+8),8)),
   event c.base 2 (some ((c.frame+16),8)),
   event c.base 3 (some ((c.frame+24),8)),
   event c.base 4 (some ((c.frame+32),8)),
   event c.base 5 (some ((c.frame+56),8))]

def getLengthEvents (c : Call) : List Observation :=
  [event c.base 6 (some ((c.a.input),8)),
   event c.base 7 (some ((c.frame+48),8)),
   event c.base 8 (some ((c.a.input+16),8)),
   event c.base 9,
   event c.base 10,
   event c.base 11]

def getIDEvents (c : Call) : List Observation :=
  [event c.base 13 (some ((c.a.input+8),8)),
   event c.base 14]

def getFlagEvents (c : Call) : List Observation :=
  [event c.base 16 (some ((c.a.input+8),8)),
   event c.base 17]

def initFrameEvents (c : Call) : List Observation :=
  [event c.base 20,
   event c.base 21 (some ((c.a.connection+1472),8)),
   event c.base 22,
   event c.base 23 (some ((c.a.connection+1464),8)),
   event c.base 24,
   event c.base 25 (some ((c.a.connection+1480),8))]

def findArgsEvents (c : Call) : List Observation :=
  [event c.base 26 (some ((c.a.connection+1520),8)),
   event c.base 27 (some ((c.frame+64),8)),
   event c.base 28 (some ((c.a.input+8),8)),
   event c.base 29,
   event c.base 30 (some ((c.frame+72),8)),
   event c.base 31,
   event c.base 32 (some ((c.frame+80),8)),
   event c.base 33,
   event c.base 34]

def getMatchEvents (c : Call) : List Observation :=
  [event c.base 36 (some ((c.frame+56),8)),
   event c.base 37 (some ((c.a.input+8),8)),
   event c.base 38,
   event c.base 39 (some ((c.frame+88),8))]

def createArgsEvents (c : Call) : List Observation :=
  [event c.base 42 (some ((c.frame+16),8)),
   event c.base 43 (some ((c.frame+48),8)),
   event c.base 44 (some ((c.frame+64),8)),
   event c.base 45,
   event c.base 46]

def getSlotEvents (c : Call) : List Observation :=
  [event c.base 48 (some ((c.frame+88),8))]

def resetWordsEvents (c : Call) : List Observation :=
  [event c.base 50 (some ((c.frame+16),8)),
   event c.base 51 (some ((c.frame+48),8)),
   event c.base 52,
   event c.base 53 (some ((c.frame+56),8)),
   event c.base 54 (some ((c.a.input+8),8)),
   event c.base 55,
   event c.base 56 (some ((c.frame+64),8)),
   event c.base 57,
   event c.base 58 (some ((c.frame+72),8))]

def resetArgsEvents (c : Call) : List Observation :=
  [event c.base 59 (some ((c.frame+72),8)),
   event c.base 60]

def indexArgsEvents (c : Call) : List Observation :=
  [event c.base 64 (some ((c.frame+16),8)),
   event c.base 65,
   event c.base 66]

def setIndexEvents (c : Call) : List Observation :=
  [event c.base 68 (some ((c.frame+16),8)),
   event c.base 69 (some ((c.frame+48),8)),
   event c.base 70,
   event c.base 71 (some ((c.frame+96),8)),
   event c.base 72 (some ((c.a.connection+1464),8))]

def dataFlagEvents (c : Call) : List Observation :=
  [event c.base 73 (some ((c.frame+56),8)),
   event c.base 74 (some ((c.a.input+8),8)),
   event c.base 75]

def dataLengthEvents (c : Call) : List Observation :=
  [event c.base 78 (some ((c.a.input+16),8))]

def dropIndexEvents (c : Call) : List Observation :=
  [event c.base 80,
   event c.base 81 (some ((c.a.connection+1464),8))]

def finValueEvents (c : Call) : List Observation :=
  [event c.base 85]

def rstValueEvents (c : Call) : List Observation :=
  [event c.base 87]

def setSignalEvents (c : Call) : List Observation :=
  [event c.base 88 (some ((c.a.connection+1480),8))]

def signalLengthEvents (c : Call) : List Observation :=
  [event c.base 89 (some ((c.a.input+16),8))]

def finishArgsEvents (c : Call) : List Observation :=
  [event c.base 175,
   event c.base 176 (some ((c.frame+24),8))]

def failureArgsEvents (c : Call) : List Observation :=
  [event c.base 179 (some ((c.frame+16),8)),
   event c.base 180 (some ((c.frame+56),8)),
   event c.base 181 (some ((c.frame+24),8)),
   event c.base 182 (some ((c.frame+32),8))]

def selectStreamEvents (c : Call) : List Observation :=
  [event c.base 91 (some ((c.frame+88),8)),
   event c.base 92 (some ((c.frame+64),8)),
   event c.base 93,
   event c.base 94 (some ((c.frame+48),8)),
   event c.base 95 (some ((c.frame+240),8)),
   event c.base 96,
   event c.base 97 (some ((c.frame+248),8))]

def setHandleEvents (c : Call) : List Observation :=
  [event c.base 98 (some ((c.a.row),8)),
   event c.base 99,
   event c.base 100,
   event c.base 101 (some ((c.frame+224),8)),
   event c.base 102,
   event c.base 103 (some ((c.frame+232),8)),
   event c.base 104 (some ((c.a.connection+1480),8))]

def setReleaseEvents (c : Call) : List Observation :=
  [event c.base 107 (some ((c.frame+88),8)),
   event c.base 108,
   event c.base 109 (some ((c.a.row+312),8)),
   event c.base 110 (some ((c.frame+72),8)),
   event c.base 111 (some ((c.a.row+288),8)),
   event c.base 112 (some ((c.frame+80),8))]

def copyConnEvents (c : Call) : List Observation :=
  [event c.base 113 (some ((c.frame+48),8)),
   event c.base 114 (some ((c.frame+96),8)),
   event c.base 115,
   event c.base 116 (some ((c.frame+104),8)),
   event c.base 117 (some ((c.a.connection+1528),8)),
   event c.base 118 (some ((c.frame+176),8)),
   event c.base 119 (some ((c.a.connection+1544),8)),
   event c.base 120 (some ((c.frame+184),8))]

def copyStreamEvents (c : Call) : List Observation :=
  [event c.base 121 (some ((c.a.row+24),8)),
   event c.base 122 (some ((c.frame+128),8)),
   event c.base 123 (some ((c.a.row+96),8)),
   event c.base 124 (some ((c.frame+136),8)),
   event c.base 125 (some ((c.a.row+104),8)),
   event c.base 126 (some ((c.frame+144),8)),
   event c.base 127 (some ((c.a.row),8)),
   event c.base 128,
   event c.base 129,
   event c.base 130 (some ((c.frame+152),8)),
   event c.base 131,
   event c.base 132 (some ((c.frame+192),8))]

def loadPrevEvents (c : Call) : List Observation :=
  [event c.base 133 (some ((c.a.row+120),8)),
   event c.base 134 (some ((c.frame+168),8)),
   event c.base 135 (some ((c.a.state+1312),8))]

def linkPrevEvents (c : Call) : List Observation :=
  [event c.base 138,
   event c.base 139,
   event c.base 140,
   event c.base 141,
   event c.base 142 (some ((c.frame+104),8))]

def loadNextEvents (c : Call) : List Observation :=
  [event c.base 143 (some ((c.a.row+112),8)),
   event c.base 144 (some ((c.frame+160),8)),
   event c.base 145,
   event c.base 146 (some ((c.frame+112),8))]

def linkNextEvents (c : Call) : List Observation :=
  [event c.base 149,
   event c.base 150,
   event c.base 151,
   event c.base 152,
   event c.base 153 (some ((c.frame+112),8))]

def getKindEvents (c : Call) : List Observation :=
  [event c.base 154,
   event c.base 155 (some ((c.frame+120),8)),
   event c.base 156 (some ((c.a.row+32),8)),
   event c.base 157]

def getPeerEvents (c : Call) : List Observation :=
  [event c.base 160 (some ((c.a.row+56),8))]

def locatePeerEvents (c : Call) : List Observation :=
  [event c.base 163,
   event c.base 164,
   event c.base 165 (some ((c.a.state+1328),8)),
   event c.base 166,
   event c.base 167 (some ((c.frame+120),8)),
   event c.base 168]

def copyPeerEvents (c : Call) : List Observation :=
  [event c.base 169 (some ((c.a.gossip+80),8)),
   event c.base 170 (some ((c.frame+200),8)),
   event c.base 171 (some ((c.a.gossip+88),8)),
   event c.base 172 (some ((c.frame+208),8)),
   event c.base 173 (some ((c.a.gossip+72),8)),
   event c.base 174 (some ((c.frame+216),8))]

def tooLongEvents (c : Call) : List Observation :=
  [event c.base 12]

def badIDEvents (c : Call) : List Observation :=
  [event c.base 15]

def reservedEvents (c : Call) : List Observation :=
  [event c.base 18,
   event c.base 19]

def existingEvents (c : Call) : List Observation :=
  [event c.base 40]

def duplicateEvents (c : Call) : List Observation :=
  [event c.base 41]

def createdEvents (c : Call) : List Observation :=
  [event c.base 49]

def afterResetEvents (c : Call) : List Observation :=
  [event c.base 62]

def missingEvents (c : Call) : List Observation :=
  [event c.base 63]

def signaledEvents (c : Call) : List Observation :=
  [event c.base 76,
   event c.base 77]

def hasDataEvents (c : Call) : List Observation :=
  [event c.base 79]

def afterDataEvents (c : Call) : List Observation :=
  [event c.base 82]

def isResetEvents (c : Call) : List Observation :=
  [event c.base 83,
   event c.base 84]

def afterFinEvents (c : Call) : List Observation :=
  [event c.base 86]

def deferSignalEvents (c : Call) : List Observation :=
  [event c.base 90]

def skipReleaseEvents (c : Call) : List Observation :=
  [event c.base 105,
   event c.base 106]

def noPrevEvents (c : Call) : List Observation :=
  [event c.base 136,
   event c.base 137]

def noNextEvents (c : Call) : List Observation :=
  [event c.base 147,
   event c.base 148]

def otherKindEvents (c : Call) : List Observation :=
  [event c.base 158,
   event c.base 159]

def noPeerEvents (c : Call) : List Observation :=
  [event c.base 161,
   event c.base 162]

def afterFinishEvents (c : Call) : List Observation :=
  [event c.base 178]


end Libp2p.MplexFrame.RISCV64
