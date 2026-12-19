import Models.CtlPruneBytes
import Models.CtlPruneRISCV64Loop
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def limitEvents (c : Call) : List Observation :=
  [event c.base 56 (some ((c.frame+64),8)),
   event c.base 57,
   event c.base 58]

def startEvents (c : Call) : List Observation :=
  [event c.base 59 (some ((c.frame+56),8)),
   event c.base 60 (some ((c.frame+16),8)),
   event c.base 61 (some ((c.a.request+16),8)),
   event c.base 62 (some ((c.frame+24),8)),
   event c.base 63 (some ((c.frame+32),8))]

def doneEvents (c : Call) : List Observation :=
  [event c.base 64]

def usedEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 65 (some ((c.a.topic i),8)),
   event c.base 66]

def sizeEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 67 (some ((c.a.topic i+16),8)),
   event c.base 68]

def matchStartEvents (c : Call) : List Observation :=
  [event c.base 69,
   event c.base 70]

def matchedEvents (c : Call) : List Observation :=
  [event c.base 71]

def letterEvents (c : Call) (i j : Nat) : List Observation :=
  [event c.base 72,
   event c.base 73 (some ((c.a.cursor (fields c.a.q).start + word j),1)),
   event c.base 74,
   event c.base 75 (some ((c.a.topic i+32+word j),1)),
   event c.base 76]

def sameEvents (c : Call) : List Observation :=
  [event c.base 77,
   event c.base 78]

def skipEvents (c : Call) : List Observation :=
  [event c.base 79,
   event c.base 80,
   event c.base 81,
   event c.base 82]

def selectEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 83 (some ((c.frame+32),8)),
   event c.base 84 (some ((c.a.cell i),8)),
   event c.base 85,
   event c.base 86]

def removeEvents (c : Call) : List Observation :=
  [event c.base 87 (some ((c.frame+16),8)),
   event c.base 88,
   event c.base 89,
   event c.base 90]

def timeoutEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 91 (some ((c.frame+32),8)),
   event c.base 92 (some ((c.frame+16),8)),
   event c.base 93 (some ((c.a.request+32),8)),
   event c.base 94 (some ((c.frame+72),8)),
   event c.base 95,
   event c.base 96 (some ((c.a.cell i+16),8)),
   event c.base 97]

def extendEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 98 (some ((c.a.cell i+16),8))]

def restoreEvents (c : Call) : List Observation :=
  [event c.base 99,
   event c.base 100 (some ((c.frame+8),8)),
   event c.base 101,
   event c.base 102]


def compareEvents (c : Call) (i : Nat) : Nat → Nat → List Observation
  | 0, _ => matchedEvents c
  | left+1, j => matchedEvents c ++ letterEvents c i j ++
      (if inputByte c.a.q j = rowByte c.a.q i j then
        sameEvents c ++ compareEvents c i left (j+1) else [])

def rowEvents (c : Call) (i : Nat) :=
  doneEvents c ++ usedEvents c i ++
  (if (c.a.q.row i).mesh.departure.used = 0 then [] else
    sizeEvents c i ++
    if (c.a.q.row i).name.length = (fields c.a.q).size.toNat then
      matchStartEvents c ++ compareEvents c i (fields c.a.q).size.toNat 0
    else [])

def walkEvents (c : Call) : Nat → Nat → List Observation
  | 0, _ => doneEvents c
  | left+1, i => rowEvents c i ++
      if hit c.a.q i then [] else skipEvents c ++ walkEvents c left (i+1)

def lookupEvents (c : Call) := limitEvents c ++
  if usable c.a.q then startEvents c ++ walkEvents c c.a.q.count 0 else []

end Libp2p.CtlPrune.RISCV64
