import Models.ConnCloseRISCV64Entry
noncomputable section

namespace Libp2p.ConnClose.RISCV64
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

def selectEvents (c : Call) : List Observation :=
  [event c.base 6 (some ((c.a.input+8),8)),
   event c.base 7,
   event c.base 8 (some ((c.a.connection),8)),
   event c.base 9,
   event c.base 10]

def getSlotEvents (c : Call) : List Observation :=
  [event c.base 14 (some ((c.frame+16),8)),
   event c.base 15 (some ((c.frame+56),8)),
   event c.base 16,
   event c.base 17 (some (((c.a.input + 8)),8)),
   event c.base 18]

def readGenEvents (c : Call) : List Observation :=
  [event c.base 19 (some ((c.a.connection),8)),
   event c.base 20,
   event c.base 21]

def sevenEvents (c : Call) : List Observation :=
  [event c.base 22]

def prepareMarkEvents (c : Call) : List Observation :=
  [event c.base 23,
   event c.base 24]

def markEvents (c : Call) : List Observation :=
  [event c.base 25 (some ((c.a.connection),8)),
   event c.base 26]

def notifyArgsEvents (c : Call) : List Observation :=
  [event c.base 28 (some ((c.frame+16),8)),
   event c.base 29 (some ((c.frame+56),8)),
   event c.base 30 (some ((c.a.input+8),8)),
   event c.base 31,
   event c.base 32 (some ((c.frame+24),8)),
   event c.base 33]

def skipPhaseEvents (c : Call) : List Observation :=
  [event c.base 11,
   event c.base 12]


end Libp2p.ConnClose.RISCV64
