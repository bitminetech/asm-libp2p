import Models.CheckEventRISCV64Blocks

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def setupEvents (c : Call) : List Observation :=
  [event c.base 0,event c.base 1 (some (c.frame+8,8))]

def cleanupEvents (c : Call) : List Observation :=
  [event c.base 284 (some (c.frame+8,8)),event c.base 285,event c.base 286]

def invalidEvents (c : Call) : List Observation :=
  [event c.base 278 none, event c.base 279 none]

def acceptEvents (c : Call) : List Observation :=
  [event c.base 280 none, event c.base 281 none]

def delegateEvents (c : Call) : List Observation :=
  [event c.base 282 none, event c.base 283 none]


end Libp2p.CheckEvent.RISCV64
