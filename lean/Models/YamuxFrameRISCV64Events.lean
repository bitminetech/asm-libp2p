import Models.YamuxFrameRISCV64Entry
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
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

def versionByteEvents (c : Call) : List Observation :=
  [event c.base 6 (some ((c.a.input),8)),
   event c.base 7 (some ((c.frame+48),8)),
   event c.base 8,
   event c.base 9 (some ((c.a.connection+1432),8)),
   event c.base 10,
   event c.base 11]

def typeFlagsEvents (c : Call) : List Observation :=
  [event c.base 13,
   event c.base 14,
   event c.base 15,
   event c.base 16 (some ((c.frame+104),8)),
   event c.base 17,
   event c.base 18,
   event c.base 19,
   event c.base 20,
   event c.base 21,
   event c.base 22,
   event c.base 23,
   event c.base 24,
   event c.base 25 (some ((c.frame+112),8))]

def streamIDEvents (c : Call) : List Observation :=
  [event c.base 26,
   event c.base 27,
   event c.base 28,
   event c.base 29,
   event c.base 30,
   event c.base 31,
   event c.base 32,
   event c.base 33,
   event c.base 34,
   event c.base 35,
   event c.base 36,
   event c.base 37,
   event c.base 38,
   event c.base 39,
   event c.base 40,
   event c.base 41,
   event c.base 42,
   event c.base 43 (some ((c.frame+72),8))]

def sizeBytesEvents (c : Call) : List Observation :=
  [event c.base 44 (some ((c.a.connection+1440),8)),
   event c.base 45,
   event c.base 46,
   event c.base 47,
   event c.base 48,
   event c.base 49,
   event c.base 50,
   event c.base 51,
   event c.base 52,
   event c.base 53,
   event c.base 54,
   event c.base 55,
   event c.base 56,
   event c.base 57,
   event c.base 58,
   event c.base 59,
   event c.base 60,
   event c.base 61,
   event c.base 62 (some ((c.frame+40),8)),
   event c.base 63 (some ((c.frame+104),8))]

def fetchIDEvents (c : Call) : List Observation :=
  [event c.base 68 (some ((c.frame+72),8))]

def chooseArgsEvents (c : Call) : List Observation :=
  [event c.base 70 (some ((c.frame+48),8)),
   event c.base 71 (some ((c.frame+64),8)),
   event c.base 72 (some ((c.frame+112),8)),
   event c.base 73,
   event c.base 74,
   event c.base 75,
   event c.base 76 (some ((c.frame+80),8)),
   event c.base 77,
   event c.base 78]

def testSynEvents (c : Call) : List Observation :=
  [event c.base 206 (some ((c.frame+112),8)),
   event c.base 207]

def getCountEvents (c : Call) : List Observation :=
  [event c.base 209 (some ((c.a.connection+1496),8))]

def ping0Events (c : Call) : List Observation :=
  [event c.base 215 (some ((c.a.connection+1504),8)),
   event c.base 216,
   event c.base 217,
   event c.base 218,
   event c.base 219 (some ((c.a.connection+1504),8))]

def ping1Events (c : Call) : List Observation :=
  [event c.base 221 (some ((c.a.connection+1504),8)),
   event c.base 222,
   event c.base 223,
   event c.base 224,
   event c.base 225,
   event c.base 226 (some ((c.a.connection+1504),8))]

def ping2Events (c : Call) : List Observation :=
  [event c.base 230 (some ((c.a.connection+1512),8)),
   event c.base 231,
   event c.base 232,
   event c.base 233,
   event c.base 234 (some ((c.a.connection+1512),8))]

def ping3Events (c : Call) : List Observation :=
  [event c.base 236 (some ((c.a.connection+1512),8)),
   event c.base 237,
   event c.base 238,
   event c.base 239,
   event c.base 240,
   event c.base 241 (some ((c.a.connection+1512),8))]

def bumpCountEvents (c : Call) : List Observation :=
  [event c.base 242,
   event c.base 243 (some ((c.a.connection+1496),8))]

def getMatchEvents (c : Call) : List Observation :=
  [event c.base 80 (some ((c.frame+88),8))]

def setFlagsEvents (c : Call) : List Observation :=
  [event c.base 83 (some ((c.frame+16),8)),
   event c.base 84 (some ((c.frame+48),8)),
   event c.base 85,
   event c.base 86 (some ((c.frame+112),8)),
   event c.base 87 (some ((c.a.connection+1480),8))]

def indexArgsEvents (c : Call) : List Observation :=
  [event c.base 89,
   event c.base 90]

def setIndexEvents (c : Call) : List Observation :=
  [event c.base 92 (some ((c.frame+16),8)),
   event c.base 93 (some ((c.frame+48),8)),
   event c.base 94,
   event c.base 95 (some ((c.frame+96),8)),
   event c.base 96 (some ((c.a.connection+1464),8))]

def getSlotEvents (c : Call) : List Observation :=
  [event c.base 97 (some ((c.frame+88),8)),
   event c.base 98,
   event c.base 99 (some ((c.frame+40),8)),
   event c.base 100 (some ((c.frame+104),8))]

def getWindowEvents (c : Call) : List Observation :=
  [event c.base 102 (some ((c.a.row+72),8))]

def setLengthEvents (c : Call) : List Observation :=
  [event c.base 105 (some ((c.a.connection+1472),8))]

def addCreditEvents (c : Call) : List Observation :=
  [event c.base 108 (some ((c.a.row+64),8)),
   event c.base 109,
   event c.base 110 (some ((c.a.row+64),8))]

def finishArgsEvents (c : Call) : List Observation :=
  [event c.base 195,
   event c.base 196 (some ((c.frame+24),8))]

def failureArgsEvents (c : Call) : List Observation :=
  [event c.base 245 (some ((c.frame+16),8)),
   event c.base 246 (some ((c.frame+56),8)),
   event c.base 247 (some ((c.frame+24),8)),
   event c.base 248 (some ((c.frame+32),8))]

def dropIndexEvents (c : Call) : List Observation :=
  [event c.base 199,
   event c.base 200 (some ((c.a.connection+1464),8))]

def getTypeEvents (c : Call) : List Observation :=
  [event c.base 201 (some ((c.frame+104),8))]

def dropLengthEvents (c : Call) : List Observation :=
  [event c.base 203 (some ((c.frame+40),8)),
   event c.base 204 (some ((c.a.connection+1472),8))]

def selectStreamEvents (c : Call) : List Observation :=
  [event c.base 111 (some ((c.frame+88),8)),
   event c.base 112 (some ((c.frame+64),8)),
   event c.base 113,
   event c.base 114 (some ((c.frame+48),8)),
   event c.base 115 (some ((c.frame+240),8)),
   event c.base 116,
   event c.base 117 (some ((c.frame+248),8))]

def setHandleEvents (c : Call) : List Observation :=
  [event c.base 118 (some ((c.a.row),8)),
   event c.base 119,
   event c.base 120,
   event c.base 121 (some ((c.frame+224),8)),
   event c.base 122,
   event c.base 123 (some ((c.frame+232),8)),
   event c.base 124 (some ((c.a.connection+1480),8)),
   event c.base 125]

def setReleaseEvents (c : Call) : List Observation :=
  [event c.base 127 (some ((c.frame+88),8)),
   event c.base 128,
   event c.base 129 (some ((c.a.row+312),8)),
   event c.base 130 (some ((c.frame+72),8)),
   event c.base 131 (some ((c.a.row+288),8)),
   event c.base 132 (some ((c.frame+80),8))]

def copyConnEvents (c : Call) : List Observation :=
  [event c.base 133 (some ((c.frame+48),8)),
   event c.base 134 (some ((c.frame+96),8)),
   event c.base 135,
   event c.base 136 (some ((c.frame+104),8)),
   event c.base 137 (some ((c.a.connection+1528),8)),
   event c.base 138 (some ((c.frame+176),8)),
   event c.base 139 (some ((c.a.connection+1544),8)),
   event c.base 140 (some ((c.frame+184),8))]

def copyStreamEvents (c : Call) : List Observation :=
  [event c.base 141 (some ((c.a.row+24),8)),
   event c.base 142 (some ((c.frame+128),8)),
   event c.base 143 (some ((c.a.row+96),8)),
   event c.base 144 (some ((c.frame+136),8)),
   event c.base 145 (some ((c.a.row+104),8)),
   event c.base 146 (some ((c.frame+144),8)),
   event c.base 147 (some ((c.a.row),8)),
   event c.base 148,
   event c.base 149,
   event c.base 150 (some ((c.frame+152),8)),
   event c.base 151,
   event c.base 152 (some ((c.frame+192),8))]

def loadPrevEvents (c : Call) : List Observation :=
  [event c.base 153 (some ((c.a.row+120),8)),
   event c.base 154 (some ((c.frame+168),8)),
   event c.base 155 (some ((c.a.state+1312),8))]

def linkPrevEvents (c : Call) : List Observation :=
  [event c.base 158,
   event c.base 159,
   event c.base 160,
   event c.base 161,
   event c.base 162 (some ((c.frame+104),8))]

def loadNextEvents (c : Call) : List Observation :=
  [event c.base 163 (some ((c.a.row+112),8)),
   event c.base 164 (some ((c.frame+160),8)),
   event c.base 165,
   event c.base 166 (some ((c.frame+112),8))]

def linkNextEvents (c : Call) : List Observation :=
  [event c.base 169,
   event c.base 170,
   event c.base 171,
   event c.base 172,
   event c.base 173 (some ((c.frame+112),8))]

def getKindEvents (c : Call) : List Observation :=
  [event c.base 174,
   event c.base 175 (some ((c.frame+120),8)),
   event c.base 176 (some ((c.a.row+32),8)),
   event c.base 177]

def getPeerEvents (c : Call) : List Observation :=
  [event c.base 180 (some ((c.a.row+56),8))]

def locatePeerEvents (c : Call) : List Observation :=
  [event c.base 183,
   event c.base 184,
   event c.base 185 (some ((c.a.state+1328),8)),
   event c.base 186,
   event c.base 187 (some ((c.frame+120),8)),
   event c.base 188]

def copyPeerEvents (c : Call) : List Observation :=
  [event c.base 189 (some ((c.a.gossip+80),8)),
   event c.base 190 (some ((c.frame+200),8)),
   event c.base 191 (some ((c.a.gossip+88),8)),
   event c.base 192 (some ((c.frame+208),8)),
   event c.base 193 (some ((c.a.gossip+72),8)),
   event c.base 194 (some ((c.frame+216),8))]

def badVersionEvents (c : Call) : List Observation :=
  [event c.base 12]

def isPingEvents (c : Call) : List Observation :=
  [event c.base 64,
   event c.base 65]

def badTypeEvents (c : Call) : List Observation :=
  [event c.base 66,
   event c.base 67]

def zeroIDEvents (c : Call) : List Observation :=
  [event c.base 69]

def rejectedEvents (c : Call) : List Observation :=
  [event c.base 81,
   event c.base 82]

def absentEvents (c : Call) : List Observation :=
  [event c.base 88]

def windowEvents (c : Call) : List Observation :=
  [event c.base 101]

def enoughEvents (c : Call) : List Observation :=
  [event c.base 103]

def overflowEvents (c : Call) : List Observation :=
  [event c.base 104]

def hasDataEvents (c : Call) : List Observation :=
  [event c.base 106]

def afterDataEvents (c : Call) : List Observation :=
  [event c.base 107]

def skipReleaseEvents (c : Call) : List Observation :=
  [event c.base 126]

def noPrevEvents (c : Call) : List Observation :=
  [event c.base 156,
   event c.base 157]

def noNextEvents (c : Call) : List Observation :=
  [event c.base 167,
   event c.base 168]

def otherKindEvents (c : Call) : List Observation :=
  [event c.base 178,
   event c.base 179]

def noPeerEvents (c : Call) : List Observation :=
  [event c.base 181,
   event c.base 182]

def afterFinishEvents (c : Call) : List Observation :=
  [event c.base 198]

def noLengthEvents (c : Call) : List Observation :=
  [event c.base 202]

def afterAbsentEvents (c : Call) : List Observation :=
  [event c.base 205]

def noSynEvents (c : Call) : List Observation :=
  [event c.base 208]

def fullEvents (c : Call) : List Observation :=
  [event c.base 210,
   event c.base 211]

def upperEvents (c : Call) : List Observation :=
  [event c.base 212,
   event c.base 213]

def oddFirstEvents (c : Call) : List Observation :=
  [event c.base 214]

def firstQueuedEvents (c : Call) : List Observation :=
  [event c.base 220]

def secondQueuedEvents (c : Call) : List Observation :=
  [event c.base 227]

def oddLastEvents (c : Call) : List Observation :=
  [event c.base 228,
   event c.base 229]

def thirdQueuedEvents (c : Call) : List Observation :=
  [event c.base 235]

def afterPingEvents (c : Call) : List Observation :=
  [event c.base 244]


end Libp2p.YamuxFrame.RISCV64
