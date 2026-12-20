import Models.RpcPartialRISCV64Entry
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def ABI (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller


def restoreEvents (c : Call) : List Observation :=
  [event c.base 191,
   event c.base 192 (some ((c.frame+8),8)),
   event c.base 193,
   event c.base 194]


def shortEvents (c : Call) : List Observation :=
  [event c.base 192 (some ((c.frame+8),8)),
   event c.base 193,
   event c.base 194]


end Libp2p.RpcPartial.RISCV64
