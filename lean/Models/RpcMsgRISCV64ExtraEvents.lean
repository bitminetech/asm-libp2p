import Models.RpcMsgRISCV64Entry
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def locateRowEvents (c : Call) : List Observation :=
  [event c.base 100 (some ((c.frame+16),8)),
   event c.base 101 (some ((c.a.state+1344),8)),
   event c.base 102,
   event c.base 103,
   event c.base 104,
   event c.base 105]

def inspectRowEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 106 (some ((x+8),8)),
   event c.base 107]

def readFlagEvents (c : Call) : List Observation :=
  [event c.base 109 (some ((c.frame+88),8))]

def readLimitEvents (c : Call) : List Observation :=
  [event c.base 111 (some ((c.frame+80),8)),
   event c.base 112 (some ((c.a.state+696),8))]

def scoreArgsEvents (c : Call) : List Observation :=
  [event c.base 114 (some ((c.frame+24),8)),
   event c.base 115 (some ((c.a.input),8)),
   event c.base 116 (some ((c.frame+96),8)),
   event c.base 117 (some ((c.frame+464),8)),
   event c.base 118 (some ((c.frame+104),8)),
   event c.base 119,
   event c.base 120 (some ((c.frame+112),8)),
   event c.base 121]

def freeArgsEvents (c : Call) : List Observation :=
  [event c.base 137 (some ((c.a.state+1424),8)),
   event c.base 138,
   event c.base 139 (some ((c.a.state+1432),8)),
   event c.base 140]

def checkRowEvents (c : Call) (ix : Nat) : List Observation :=
  [event c.base 142 (some (((c.a.state+slot c.a.q ix)),8)),
   event c.base 143,
   event c.base 144]

def advanceRowEvents (c : Call) : List Observation :=
  [event c.base 146,
   event c.base 147,
   event c.base 148]

def saveSlotEvents (c : Call) : List Observation :=
  [event c.base 150 (some ((c.frame+96),8)),
   event c.base 151,
   event c.base 152,
   event c.base 153,
   event c.base 154 (some ((c.frame+104),8))]

def readSpaceEvents (c : Call) : List Observation :=
  [event c.base 155 (some ((c.frame+32),8)),
   event c.base 156 (some ((c.a.actions),8)),
   event c.base 157 (some ((c.a.actions+8),8)),
   event c.base 158 (some ((c.a.actions+16),8)),
   event c.base 159,
   event c.base 160]

def requiredEvents (c : Call) : List Observation :=
  [event c.base 161 (some ((c.frame+128),8)),
   event c.base 162,
   event c.base 163,
   event c.base 164]

def allocArgsEvents (c : Call) : List Observation :=
  [event c.base 167,
   event c.base 168 (some ((c.frame+480),8)),
   event c.base 169 (some ((c.frame+488),8)),
   event c.base 170,
   event c.base 171 (some ((c.frame+496),8)),
   event c.base 172 (some ((c.frame+16),8)),
   event c.base 173,
   event c.base 174]

def readOffEvents (c : Call) : List Observation :=
  [event c.base 176 (some ((c.frame+472),8))]

def dataDestEvents (c : Call) : List Observation :=
  [event c.base 178 (some ((c.frame+16),8)),
   event c.base 179,
   event c.base 180 (some ((c.frame+80),8))]

def dataStartEvents (c : Call) : List Observation :=
  [event c.base 182 (some ((c.frame+72),8)),
   event c.base 183]

def setHeaderEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 190 (some ((c.frame+96),8)),
   event c.base 191 (some ((c.frame+104),8)),
   event c.base 192,
   event c.base 193,
   event c.base 194,
   event c.base 195,
   event c.base 196 (some ((x),8))]

def setOwnerEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 197 (some ((c.frame+24),8)),
   event c.base 198 (some ((c.a.input),8)),
   event c.base 199 (some ((x+8),8)),
   event c.base 200 (some ((c.frame+464),8)),
   event c.base 201 (some ((x+16),8))]

def setBodyEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 202 (some ((c.frame+472),8)),
   event c.base 203 (some ((x+24),8)),
   event c.base 204 (some ((c.frame+80),8)),
   event c.base 205 (some ((x+32),8))]

def setTimeEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 206 (some ((c.frame+40),8)),
   event c.base 207 (some ((c.a.now),8)),
   event c.base 208 (some ((x+40),8))]

def eraseFirstEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 209,
   event c.base 210 (some ((x+48),8)),
   event c.base 211 (some ((x+56),8)),
   event c.base 212 (some ((x+64),8))]

def eraseLastEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 213 (some ((x+72),8)),
   event c.base 214 (some ((x+80),8)),
   event c.base 215 (some ((x+88),8))]

def updateCountEvents (c : Call) : List Observation :=
  [event c.base 216 (some ((c.frame+32),8)),
   event c.base 217 (some ((c.frame+496),8)),
   event c.base 218 (some ((c.a.actions+16),8))]

def startActionEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 219 (some ((c.frame+480),8)),
   event c.base 220 (some ((c.frame+488),8)),
   event c.base 221 (some ((x),8)),
   event c.base 222,
   event c.base 223 (some ((x+8),8))]

def giveHandlesEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 224 (some ((c.frame+104),8)),
   event c.base 225 (some ((x+16),8)),
   event c.base 226 (some ((c.frame+48),8)),
   event c.base 227 (some ((x+24),8))]

def giveBodyEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 228 (some ((c.frame+472),8)),
   event c.base 229 (some ((x+32),8)),
   event c.base 230 (some ((c.frame+80),8)),
   event c.base 231 (some ((x+40),8)),
   event c.base 232 (some ((c.frame+128),8)),
   event c.base 233 (some ((x+48),8))]

def paddingEvents (c : Call) (x y : Word) : List Observation :=
  [event c.base 234,
   event c.base 235,
   event c.base 236,
   event c.base 237 (some ((((y + x) - 8)),8))]

def nameStartEvents (c : Call) : List Observation :=
  [event c.base 238,
   event c.base 239,
   event c.base 240,
   event c.base 241 (some ((c.frame+128),8))]


end Libp2p.RpcMsg.RISCV64
