import Models.CtlPruneRISCV64Scan
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def testEvents (c : Call) : List Observation :=
  [event c.base 23 (some ((c.frame+80),8)),
   event c.base 24,
   event c.base 25]

def advanceEvents (c : Call) : List Observation :=
  [event c.base 26 (some ((c.frame+40),8)),
   event c.base 27 (some ((c.frame+48),8)),
   event c.base 28 (some ((c.frame+120),8)),
   event c.base 29,
   event c.base 30 (some ((c.frame+40),8)),
   event c.base 31,
   event c.base 32 (some ((c.frame+48),8)),
   event c.base 33 (some ((c.frame+88),8)),
   event c.base 34 (some ((c.frame+96),8)),
   event c.base 35 (some ((c.frame+104),8))]


end Libp2p.CtlPrune.RISCV64
