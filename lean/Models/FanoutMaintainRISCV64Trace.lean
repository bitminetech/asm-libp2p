import Models.FanoutMaintainRISCV64Entry
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def leadEvents (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some ((c.frame+88),8)),
   event c.base 2 (some ((c.frame),8)),
   event c.base 3 (some ((c.frame+8),8)),
   event c.base 4 (some ((c.frame+16),8)),
   event c.base 5 (some ((c.frame+24),8)),
   event c.base 6 (some ((c.frame+32),8)),
   event c.base 7 (some ((c.frame+40),8)),
   event c.base 8 (some ((c.a.transfer),8)),
   event c.base 9 (some ((c.frame+48),8)),
   event c.base 10 (some ((c.a.transfer+48),8)),
   event c.base 11 (some ((c.frame+56),8)),
   event c.base 12 (some ((c.a.transfer+40),8)),
   event c.base 13 (some ((c.a.topic+304),8)),
   event c.base 14,
   event c.base 15 (some ((c.a.transfer+56),8)),
   event c.base 16]

def expireEvents (c : Call) : List Observation :=
  [event c.base 17 (some ((c.a.transfer),8)),
   event c.base 18 (some ((c.frame+56),8)),
   event c.base 19 (some ((c.a.topic+8),8)),
   event c.base 20 (some ((c.a.topic+312),8)),
   event c.base 21,
   event c.base 22 (some ((c.a.topic+288),8)),
   event c.base 23,
   event c.base 24]

def releaseEvents (c : Call) : List Observation :=
  [event c.base 25 (some ((c.a.topic),8)),
   event c.base 26]

def intakeEvents (c : Call) : List Observation :=
  [event c.base 27]

def resetEvents (c : Call) : List Observation :=
  [event c.base 28 (some ((c.frame),8)),
   event c.base 29 (some ((c.frame+8),8)),
   event c.base 30 (some ((c.frame+16),8)),
   event c.base 31 (some ((c.frame+24),8)),
   event c.base 32 (some ((c.frame+32),8)),
   event c.base 33 (some ((c.a.transfer),8)),
   event c.base 34 (some ((c.a.topic+296),8)),
   event c.base 35 (some ((c.a.transfer+8),8)),
   event c.base 36 (some ((c.frame+48),8)),
   event c.base 37]

def clearEvents (c : Call) (j : Nat) : List Observation :=
  [event c.base 38,
   event c.base 39 (some ((c.a.flags j),8)),
   event c.base 40,
   event c.base 41 (some ((c.a.flags j),8)),
   event c.base 42,
   event c.base 43,
   event c.base 44]

def clearedEvents (c : Call) : List Observation :=
  [event c.base 38]

def rewindEvents (c : Call) : List Observation :=
  [event c.base 45]

def keepEvents (c : Call) (j : Nat) : List Observation :=
  [event c.base 46,
   event c.base 47,
   event c.base 48,
   event c.base 49 (some ((c.a.item j),4)),
   event c.base 50,
   event c.base 51,
   event c.base 52 (some ((c.a.flags (((retained c.a.q)[j]?.getD 0)).toNat),8)),
   event c.base 53,
   event c.base 54 (some ((c.a.flags (((retained c.a.q)[j]?.getD 0)).toNat),8)),
   event c.base 55,
   event c.base 56]

def keptEvents (c : Call) : List Observation :=
  [event c.base 46]

def capacityEvents (c : Call) : List Observation :=
  [event c.base 57 (some ((c.frame+56),8)),
   event c.base 58]

def chooseEvents (c : Call) : List Observation :=
  [event c.base 59,
   event c.base 60 (some ((c.frame+56),8)),
   event c.base 61 (some ((c.frame+48),8)),
   event c.base 62 (some ((c.a.transfer),8)),
   event c.base 63 (some ((c.a.transfer+16),8)),
   event c.base 64,
   event c.base 65 (some ((c.a.transfer+24),8)),
   event c.base 66]

def setupEvents (c : Call) : List Observation :=
  [event c.base 67 (some ((c.frame+16),8)),
   event c.base 68 (some ((c.frame+24),8)),
   event c.base 69 (some ((c.a.transfer),8)),
   event c.base 70 (some ((c.frame+64),8)),
   event c.base 71 (some ((c.frame+72),8)),
   event c.base 72,
   event c.base 73 (some ((c.frame+40),8)),
   event c.base 74]

def compareEvents (c : Call) : List Observation :=
  [event c.base 75 (some ((c.frame),8)),
   event c.base 76 (some ((c.frame+8),8)),
   event c.base 77 (some ((c.frame+16),8)),
   event c.base 78 (some ((c.frame+24),8)),
   event c.base 79 (some ((c.frame+32),8)),
   event c.base 80 (some ((c.frame+56),8)),
   event c.base 81 (some ((c.frame+72),8)),
   event c.base 82]

def lowerEvents (c : Call) : List Observation :=
  [event c.base 83]

def resumeEvents (c : Call) : List Observation :=
  [event c.base 84 (some ((c.a.topic+296),8)),
   event c.base 85,
   event c.base 86 (some ((c.a.topic+296),8)),
   event c.base 87 (some ((c.a.transfer+8),8)),
   event c.base 88]

def visitEvents (c : Call) (j : Nat) : List Observation :=
  [event c.base 89,
   event c.base 90,
   event c.base 91,
   event c.base 92 (some ((c.a.item j),4)),
   event c.base 93,
   event c.base 94,
   event c.base 95 (some ((c.a.flags (permuted c.a.q j).toNat),8)),
   event c.base 96,
   event c.base 97 (some ((c.a.flags (permuted c.a.q j).toNat),8)),
   event c.base 98,
   event c.base 99]

def stopEvents (c : Call) : List Observation :=
  [event c.base 89]

def restoreEvents (c : Call) : List Observation :=
  [event c.base 100,
   event c.base 101 (some ((c.frame+88),8)),
   event c.base 102,
   event c.base 103]

def drawEvents (c : Call) :=
  compareEvents c ++ (if (pool c.a.q).length < deficit c.a.q then lowerEvents c else []) ++
  resumeEvents c

def walkEvents (c : Call) (n : Nat) := (List.range n).flatMap (visitEvents c)

end Libp2p.FanoutMaintain.RISCV64
