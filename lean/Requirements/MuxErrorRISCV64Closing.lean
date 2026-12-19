import Models.MuxErrorRISCV64Entry
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def ABI (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller


def restoreEvents (c : Call) : List Observation :=
  [event c.base 8,
   event c.base 9 (some ((c.frame+8),8)),
   event c.base 10,
   event c.base 11]


end Libp2p.MuxError.RISCV64
