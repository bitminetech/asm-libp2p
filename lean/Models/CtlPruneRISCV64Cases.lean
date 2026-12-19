import Models.CtlPruneRISCV64Post
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def nameEvents (c : Call) : List Observation :=
  [event c.base 36,
   event c.base 37,
   event c.base 38,
   event c.base 39,
   event c.base 40,
   event c.base 41 (some ((c.frame+56),8)),
   event c.base 42 (some ((c.frame+112),8)),
   event c.base 43 (some ((c.frame+64),8)),
   event c.base 44]

def badNameEvents (c : Call) : List Observation :=
  [event c.base 36,
   event c.base 37,
   event c.base 38,
   event c.base 39]

def extensionEvents (c : Call) : List Observation :=
  [event c.base 36,
   event c.base 37,
   event c.base 45,
   event c.base 46]

def badDelayEvents (c : Call) : List Observation :=
  [event c.base 36,
   event c.base 37,
   event c.base 45,
   event c.base 46,
   event c.base 47]

def shortDelayEvents (c : Call) : List Observation :=
  [event c.base 36,
   event c.base 37,
   event c.base 45,
   event c.base 46,
   event c.base 47,
   event c.base 48,
   event c.base 49,
   event c.base 50,
   event c.base 52,
   event c.base 53,
   event c.base 54 (some ((c.frame+72),8)),
   event c.base 55]

def longDelayEvents (c : Call) : List Observation :=
  [event c.base 36,
   event c.base 37,
   event c.base 45,
   event c.base 46,
   event c.base 47,
   event c.base 48,
   event c.base 49,
   event c.base 50,
   event c.base 51,
   event c.base 52,
   event c.base 53,
   event c.base 54 (some ((c.frame+72),8)),
   event c.base 55]


def updateEvents (c : Call) (r : PbNext.Response) : List Observation :=
  if r.key >>> 3 = 1 then
    if r.key &&& 7#64 = 2 then nameEvents c else badNameEvents c
  else if r.key >>> 3 = 3 then
    if r.key &&& 7#64 = 0 then
      if r.value < 86400 then shortDelayEvents c else longDelayEvents c
    else badDelayEvents c
  else extensionEvents c

end Libp2p.CtlPrune.RISCV64
