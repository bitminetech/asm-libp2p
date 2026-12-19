import Models.ConnTeardownRISCV64Entry
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def leadEvents (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some ((c.frame+8),8)),
   event c.base 2 (some ((c.frame+16),8)),
   event c.base 3 (some ((c.frame+24),8)),
   event c.base 4 (some ((c.a.now),8)),
   event c.base 5 (some ((c.frame+32),8)),
   event c.base 6 (some ((c.a.input),8)),
   event c.base 7 (some ((c.frame+40),8)),
   event c.base 8 (some ((c.a.input+8),8)),
   event c.base 9 (some ((c.frame+48),8))]

def readHeadEvents (c : Call) : List Observation :=
  [event c.base 10 (some ((c.frame+16),8)),
   event c.base 11 (some ((c.frame+48),8)),
   event c.base 12,
   event c.base 13 (some ((c.a.connection+1520),8))]

def tablesEvents (c : Call) : List Observation :=
  [event c.base 16 (some ((c.frame+88),8)),
   event c.base 17 (some ((c.a.state+1312),8)),
   event c.base 18,
   event c.base 19]

def streamOffsetEvents (c : Call) : List Observation :=
  [event c.base 20]

def streamPointerEvents (c : Call) : List Observation :=
  [event c.base 21 (some ((c.frame+64),8)),
   event c.base 22]

def followingEvents (c : Call) : List Observation :=
  [event c.base 60,
   event c.base 61,
   event c.base 62,
   event c.base 63,
   event c.base 64 (some ((c.frame+112),8))]

def allocationsEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [event c.base 23 (some ((c.a.stream r+312),8)),
   event c.base 24 (some ((c.frame+72),8)),
   event c.base 25 (some ((c.a.stream r+288),8)),
   event c.base 26 (some ((c.frame+80),8))]

def ownerEvents (c : Call) : List Observation :=
  [event c.base 27 (some ((c.frame+48),8)),
   event c.base 28 (some ((c.frame+96),8)),
   event c.base 29,
   event c.base 30 (some ((c.frame+104),8))]

def countsEvents (c : Call) : List Observation :=
  [event c.base 31 (some ((c.a.connection+1528),8)),
   event c.base 32 (some ((c.frame+176),8)),
   event c.base 33 (some ((c.a.connection+1544),8)),
   event c.base 34 (some ((c.frame+184),8))]

def metadataEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [event c.base 35 (some ((c.a.connection+1464),8)),
   event c.base 36 (some ((c.frame+192),8)),
   event c.base 37 (some ((c.a.stream r+24),8)),
   event c.base 38 (some ((c.frame+128),8))]

def queueEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [event c.base 39 (some ((c.a.stream r+96),8)),
   event c.base 40 (some ((c.frame+136),8)),
   event c.base 41 (some ((c.a.stream r+104),8)),
   event c.base 42 (some ((c.frame+144),8))]

def generationEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [event c.base 43 (some ((c.a.stream r),8)),
   event c.base 44,
   event c.base 45 (some ((c.frame+88),8)),
   event c.base 46]

def stampEvents (c : Call) : List Observation :=
  [event c.base 47 (some ((c.frame+224),8)),
   event c.base 48,
   event c.base 49 (some ((c.frame+152),8)),
   event c.base 50,
   event c.base 51 (some ((c.frame+232),8))]

def linksEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [event c.base 52,
   event c.base 53 (some ((c.frame+168),8)),
   event c.base 54 (some ((c.a.stream r+112),8)),
   event c.base 55 (some ((c.frame+160),8)),
   event c.base 56,
   event c.base 57 (some ((c.frame+112),8))]

def readKindEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [event c.base 65,
   event c.base 66 (some ((c.frame+120),8)),
   event c.base 67 (some ((c.a.stream r+32),8)),
   event c.base 68]

def readPeerEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [event c.base 71 (some ((c.a.stream r+56),8))]

def outgoingEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [event c.base 80 (some ((c.a.row r+80),8)),
   event c.base 81 (some ((c.frame+200),8)),
   event c.base 82 (some ((c.a.row r+88),8)),
   event c.base 83 (some ((c.frame+208),8))]

def readyEvents (c : Call) (r : StreamKill.Request) : List Observation :=
  [event c.base 84 (some ((c.a.row r+72),8)),
   event c.base 85 (some ((c.frame+216),8))]

def killArgsEvents (c : Call) : List Observation :=
  [event c.base 86,
   event c.base 87 (some ((c.frame+24),8))]

def peerValueEvents (c : Call) : List Observation :=
  [event c.base 90 (some ((c.a.connection+16),8))]

def detachEvents (c : Call) : List Observation :=
  [event c.base 93,
   event c.base 94 (some ((c.a.connection+16),8))]

def queryEvents (c : Call) : List Observation :=
  [event c.base 95 (some ((c.frame+64),8)),
   event c.base 96 (some ((c.frame+48),8)),
   event c.base 97 (some ((c.frame+72),8))]

def seekArgsEvents (c : Call) : List Observation :=
  [event c.base 110,
   event c.base 111]

def answerEvents (c : Call) : List Observation :=
  [event c.base 113 (some ((c.frame+80),8))]

def readFlagsEvents (c : Call) : List Observation :=
  [event c.base 164 (some ((c.a.connection+8),8)),
   event c.base 165,
   event c.base 166]

def reportedEvents (c : Call) : List Observation :=
  [event c.base 168,
   event c.base 169]

def markEvents (c : Call) : List Observation :=
  [event c.base 171,
   event c.base 172 (some ((c.a.connection+8),8))]

def sizeArgEvents (c : Call) : List Observation :=
  [event c.base 173,
   event c.base 174 (some ((c.frame+64),8)),
   event c.base 175,
   event c.base 176 (some ((c.frame+72),8))]

def reserveArgsEvents (c : Call) : List Observation :=
  [event c.base 177 (some ((c.frame+24),8)),
   event c.base 178]

def releaseAddressEvents (c : Call) : List Observation :=
  [event c.base 194 (some ((c.frame+16),8)),
   event c.base 195 (some ((c.frame+48),8)),
   event c.base 196,
   event c.base 197 (some ((c.a.connection+128),8))]

def releaseArgsEvents (c : Call) : List Observation :=
  [event c.base 198 (some ((c.frame+64),8)),
   event c.base 199]

def restoreAddressEvents (c : Call) : List Observation :=
  [event c.base 201 (some ((c.frame+16),8)),
   event c.base 202 (some ((c.frame+48),8)),
   event c.base 203,
   event c.base 204]

def clearParserEvents (c : Call) : List Observation :=
  [event c.base 205 (some ((c.a.connection+128),8)),
   event c.base 206 (some ((c.a.connection+136),8)),
   event c.base 207 (some ((c.a.connection+152),8)),
   event c.base 208 (some ((c.a.connection+1624),8))]

def departureEvents (c : Call) : List Observation :=
  [event c.base 144 (some ((c.frame+16),8)),
   event c.base 145 (some ((c.frame+32),8)),
   event c.base 146 (some ((c.frame+72),8)),
   event c.base 147 (some ((c.a.state+1352),8)),
   event c.base 148 (some ((c.frame+80),8))]

def departArgsEvents (c : Call) : List Observation :=
  [event c.base 160,
   event c.base 161 (some ((c.frame+24),8))]

def timeTagEvents (c : Call) : List Observation :=
  [event c.base 187 (some ((c.frame+16),8)),
   event c.base 188 (some ((c.frame+48),8)),
   event c.base 189,
   event c.base 190 (some ((c.a.connection+24),8))]

def reasonArgEvents (c : Call) : List Observation :=
  [event c.base 191 (some ((c.a.record+16),8))]

def reasonValueEvents (c : Call) : List Observation :=
  [event c.base 192 (some ((c.frame+40),8)),
   event c.base 193 (some ((c.a.record+24),8))]

def peerOffsetOfEvents (c : Call) : List Observation :=
  [event c.base 74,
   event c.base 75,
   event c.base 76 (some ((c.a.state+1328),8)),
   event c.base 77]

def rowPointerEvents (c : Call) : List Observation :=
  [event c.base 78 (some ((c.frame+120),8)),
   event c.base 79]

def recordOffsetEvents (c : Call) : List Observation :=
  [event c.base 98,
   event c.base 99,
   event c.base 100 (some ((c.a.state+1328),8)),
   event c.base 101]

def peerPointerEvents (c : Call) : List Observation :=
  [event c.base 102]

def rememberPeerEvents (c : Call) : List Observation :=
  [event c.base 103 (some ((c.frame+56),8)),
   event c.base 104 (some ((c.a.peer+8),8))]

def primaryOffsetEvents (c : Call) : List Observation :=
  [event c.base 105,
   event c.base 106,
   event c.base 107 (some ((c.a.state+1296),8)),
   event c.base 108]

def replacementEvents (c : Call) : List Observation :=
  [event c.base 115 (some ((c.frame+16),8)),
   event c.base 116 (some ((c.frame+56),8)),
   event c.base 117 (some ((c.a.state+1296),8)),
   event c.base 118,
   event c.base 119]

def commitIndexEvents (c : Call) : List Observation :=
  [event c.base 127 (some ((c.a.peer+8),8)),
   event c.base 128]

def directionBitsEvents (c : Call) : List Observation :=
  [event c.base 129 (some ((c.a.other+8),8)),
   event c.base 130,
   event c.base 131 (some ((c.a.peer+72),8)),
   event c.base 132,
   event c.base 133]

def commitFlagsEvents (c : Call) : List Observation :=
  [event c.base 134 (some ((c.a.peer+72),8))]

def addressLoEvents (c : Call) : List Observation :=
  [event c.base 135 (some ((c.a.other+48),8)),
   event c.base 136 (some ((c.a.peer+96),8))]

def addressHiEvents (c : Call) : List Observation :=
  [event c.base 137 (some ((c.a.other+56),8)),
   event c.base 138 (some ((c.a.peer+104),8))]

def addressFamilyEvents (c : Call) : List Observation :=
  [event c.base 139 (some ((c.a.other+32),8)),
   event c.base 140 (some ((c.a.peer+112),8))]

def restartArgsEvents (c : Call) : List Observation :=
  [event c.base 141]

def columnEvents (c : Call) : List Observation :=
  [event c.base 149 (some ((c.frame+64),8)),
   event c.base 150,
   event c.base 151,
   event c.base 152 (some ((c.a.state+1360),8)),
   event c.base 153]

def downFieldsEvents (c : Call) : List Observation :=
  [event c.base 154 (some ((c.frame+88),8)),
   event c.base 155 (some ((c.a.state+1344),8)),
   event c.base 156 (some ((c.frame+96),8))]

def peerFieldEvents (c : Call) : List Observation :=
  [event c.base 157 (some ((c.frame+56),8)),
   event c.base 158,
   event c.base 159 (some ((c.frame+104),8))]

def actionCursorEvents (c : Call) : List Observation :=
  [event c.base 181 (some ((c.frame+24),8)),
   event c.base 182 (some ((c.a.actions+8),8)),
   event c.base 183 (some ((c.a.actions+16),8)),
   event c.base 184]

def actionBodyEvents (c : Call) : List Observation :=
  [event c.base 185,
   event c.base 186]

def scaleConstantEvents (c : Call) : List Observation :=
  [event c.base 120,
   event c.base 121,
   event c.base 122,
   event c.base 123]

def scaleIndexEvents (c : Call) : List Observation :=
  [event c.base 124,
   event c.base 125,
   event c.base 126]

def emptyEvents (c : Call) : List Observation :=
  [event c.base 14,
   event c.base 15]

def lastLinkEvents (c : Call) : List Observation :=
  [event c.base 58,
   event c.base 59]

def skipKindEvents (c : Call) : List Observation :=
  [event c.base 69,
   event c.base 70]

def missingEvents (c : Call) : List Observation :=
  [event c.base 72,
   event c.base 73]

def againEvents (c : Call) : List Observation :=
  [event c.base 89]

def unboundEvents (c : Call) : List Observation :=
  [event c.base 91,
   event c.base 92]

def secondaryEvents (c : Call) : List Observation :=
  [event c.base 109]

def noOtherEvents (c : Call) : List Observation :=
  [event c.base 114]

def inboundEvents (c : Call) : List Observation :=
  [event c.base 167]

def alreadyEvents (c : Call) : List Observation :=
  [event c.base 170]

def fullEvents (c : Call) : List Observation :=
  [event c.base 180]

def afterUpEvents (c : Call) : List Observation :=
  [event c.base 143]

def afterDownEvents (c : Call) : List Observation :=
  [event c.base 163]


end Libp2p.ConnTeardown.RISCV64
