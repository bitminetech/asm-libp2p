import Models.RpcSubRISCV64Events
import Models.RpcSubRISCV64Entry
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def readBitEvents (c : Call) : List Observation :=
  [event c.base 147 (some ((c.frame+72),8))]

def readIndexEvents (c : Call) : List Observation :=
  [event c.base 149 (some ((c.frame+464),8))]

def initRowEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 152 (some ((c.frame+104),8)),
   event c.base 153,
   event c.base 154 (some ((x),8)),
   event c.base 155,
   event c.base 156 (some ((x+8),8)),
   event c.base 157 (some ((c.frame+128),8)),
   event c.base 158 (some ((x+16),8)),
   event c.base 159 (some ((c.frame+200),8)),
   event c.base 160 (some ((x+24),8))]

def startClearEvents (c : Call) : List Observation :=
  [event c.base 161,
   event c.base 162,
   event c.base 163]

def clearWordEvents (c : Call) (y : Word) : List Observation :=
  [event c.base 164 (some ((y),8)),
   event c.base 165,
   event c.base 166]

def startPublishEvents (c : Call) : List Observation :=
  [event c.base 168,
   event c.base 169,
   event c.base 170,
   event c.base 171 (some ((c.frame+128),8))]

def addOneEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 178 (some ((c.frame+104),8)),
   event c.base 179 (some ((x+312),8)),
   event c.base 180,
   event c.base 181 (some ((x+312),8))]

def setFlagsEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 182 (some ((c.frame+96),8)),
   event c.base 183 (some ((x),8)),
   event c.base 184,
   event c.base 185 (some ((c.frame+80),8)),
   event c.base 186,
   event c.base 187,
   event c.base 188 (some ((x),8))]

def meshBitEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 190 (some ((c.frame+96),8)),
   event c.base 191 (some ((x),8)),
   event c.base 192]

def removeArgsEvents (c : Call) : List Observation :=
  [event c.base 194 (some ((c.frame+104),8)),
   event c.base 195 (some ((c.frame+40),8)),
   event c.base 196 (some ((c.frame+16),8)),
   event c.base 197]

def dropFanoutEvents (c : Call) (x y : Word) : List Observation :=
  [event c.base 210 (some ((c.frame+96),8)),
   event c.base 211 (some ((c.frame+104),8)),
   event c.base 212 (some ((x),8)),
   event c.base 213,
   event c.base 214,
   event c.base 215,
   event c.base 216 (some ((y+296),8)),
   event c.base 217,
   event c.base 218 (some ((y+296),8)),
   event c.base 219,
   event c.base 220 (some ((x),8))]

def dropSubscriberEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 221 (some ((x+312),8)),
   event c.base 222,
   event c.base 223 (some ((x+312),8))]

def checkUnusedEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 224 (some ((x+8),8)),
   event c.base 225 (some ((x+288),8)),
   event c.base 226,
   event c.base 227,
   event c.base 228]

def releaseEvents (c : Call) (x : Word) : List Observation :=
  [event c.base 230 (some ((x),8))]


end Libp2p.RpcSub.RISCV64
