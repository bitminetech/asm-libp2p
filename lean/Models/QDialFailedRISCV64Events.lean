import Models.QDialFailedRISCV64Entry
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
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

def searchArgsEvents (c : Call) : List Observation :=
  [event c.base 6]

def loadOffsetEvents (c : Call) : List Observation :=
  [event c.base 8 (some ((c.frame+48),8))]

def connectionEvents (c : Call) : List Observation :=
  [event c.base 10 (some ((c.frame+16),8)),
   event c.base 11]

def flagWordEvents (c : Call) : List Observation :=
  [event c.base 12 (some ((c.a.connection+8),8)),
   event c.base 13]

def headerEvents (c : Call) : List Observation :=
  [event c.base 15 (some ((c.a.connection),8)),
   event c.base 16]

def reasonArgsEvents (c : Call) : List Observation :=
  [event c.base 19 (some ((c.frame+56),8)),
   event c.base 20,
   event c.base 21]

def teardownArgsEvents (c : Call) : List Observation :=
  [event c.base 23 (some ((c.frame+16),8)),
   event c.base 24,
   event c.base 25 (some ((c.frame+24),8)),
   event c.base 26 (some ((c.frame+32),8))]

def releaseArgsEvents (c : Call) : List Observation :=
  [event c.base 28 (some ((c.frame+16),8)),
   event c.base 29]

def missEvents (c : Call) : List Observation :=
  [event c.base 9]

def transportEvents (c : Call) : List Observation :=
  [event c.base 14]

def inactiveEvents (c : Call) : List Observation :=
  [event c.base 17,
   event c.base 18]


end Libp2p.QDialFailed.RISCV64
