import Models.CtlPruneRISCV64Entry
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def leadEvents (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some ((c.frame+8),8)),
   event c.base 2 (some ((c.frame+16),8)),
   event c.base 3 (some ((c.frame+24),8)),
   event c.base 4 (some ((c.frame+32),8)),
   event c.base 5 (some ((c.a.request),8)),
   event c.base 6,
   event c.base 7 (some ((c.frame+40),8)),
   event c.base 8 (some ((c.a.request+8),8)),
   event c.base 9 (some ((c.frame+48),8)),
   event c.base 10 (some ((c.frame+56),8)),
   event c.base 11,
   event c.base 12 (some ((c.frame+64),8)),
   event c.base 13 (some ((c.a.request+24),8)),
   event c.base 14 (some ((c.frame+72),8))]

def prepareEvents (c : Call) : List Observation :=
  [event c.base 15 (some ((c.frame+40),8)),
   event c.base 16 (some ((c.frame+48),8)),
   event c.base 17,
   event c.base 18,
   event c.base 19 (some ((c.frame+80),8)),
   event c.base 20 (some ((c.frame+88),8)),
   event c.base 21,
   event c.base 22]


end Libp2p.CtlPrune.RISCV64
