import Models.MuxErrorRISCV64Entry
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def leadEvents (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some ((c.frame+8),8)),
   event c.base 2 (some ((c.a.input),8)),
   event c.base 3,
   event c.base 4 (some ((c.frame+16),8)),
   event c.base 5 (some ((c.frame+24),8))]

def prepareEvents (c : Call) : List Observation :=
  [event c.base 6]


end Libp2p.MuxError.RISCV64
