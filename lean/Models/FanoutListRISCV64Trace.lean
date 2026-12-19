import Models.FanoutListRISCV64Entry
noncomputable section

namespace Libp2p.FanoutList.RISCV64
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
   event c.base 10 (some ((c.a.transfer+16),8)),
   event c.base 11 (some ((c.frame+56),8)),
   event c.base 12 (some ((c.a.transfer+40),8)),
   event c.base 13 (some ((c.a.topic+304),8)),
   event c.base 14 (some ((c.a.topic+296),8)),
   event c.base 15]

def chooseEvents (c : Call) : List Observation :=
  [event c.base 16 (some ((c.a.transfer+16),8)),
   event c.base 17]

def setupEvents (c : Call) : List Observation :=
  [event c.base 18 (some ((c.frame+16),8)),
   event c.base 19 (some ((c.frame+24),8)),
   event c.base 20 (some ((c.a.transfer),8)),
   event c.base 21 (some ((c.frame+64),8)),
   event c.base 22 (some ((c.frame+72),8)),
   event c.base 23,
   event c.base 24 (some ((c.frame+40),8)),
   event c.base 25]

def compareEvents (c : Call) : List Observation :=
  [event c.base 26 (some ((c.frame),8)),
   event c.base 27 (some ((c.frame+8),8)),
   event c.base 28 (some ((c.frame+16),8)),
   event c.base 29 (some ((c.frame+24),8)),
   event c.base 30 (some ((c.frame+32),8)),
   event c.base 31 (some ((c.frame+56),8)),
   event c.base 32 (some ((c.frame+72),8)),
   event c.base 33]

def lowerEvents (c : Call) : List Observation :=
  [event c.base 34]

def resumeEvents (c : Call) : List Observation :=
  [event c.base 35 (some ((c.a.topic+296),8)),
   event c.base 36 (some ((c.a.transfer+8),8)),
   event c.base 37]

def visitEvents (c : Call) (j : Nat) : List Observation :=
  [event c.base 38,
   event c.base 39,
   event c.base 40,
   event c.base 41 (some ((c.a.item j),4)),
   event c.base 42,
   event c.base 43,
   event c.base 44 (some ((c.a.flags (permuted c.a.q j).toNat),8)),
   event c.base 45,
   event c.base 46 (some ((c.a.flags (permuted c.a.q j).toNat),8)),
   event c.base 47,
   event c.base 48]

def stopEvents (c : Call) : List Observation :=
  [event c.base 38]

def publishEvents (c : Call) : List Observation :=
  [event c.base 49 (some ((c.frame+48),8)),
   event c.base 50 (some ((c.a.transfer),8)),
   event c.base 51,
   event c.base 52 (some ((c.a.transfer+16),8)),
   event c.base 53,
   event c.base 54,
   event c.base 55 (some ((c.a.transfer+32),8)),
   event c.base 56]

def restoreEvents (c : Call) : List Observation :=
  [event c.base 57 (some ((c.frame+88),8)),
   event c.base 58,
   event c.base 59]

def drawEvents (c : Call) :=
  compareEvents c ++ (if (pool c.a.q).length < c.a.q.degree then lowerEvents c else []) ++
  resumeEvents c

def walkEvents (c : Call) (n : Nat) := (List.range n).flatMap (visitEvents c)

end Libp2p.FanoutList.RISCV64
