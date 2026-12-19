import Models.OnUnsubscribeRISCV64Walk
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def tableEvents (c : Call) : List Observation :=
  [event c.base 34 (some ((c.frame+24),8)),
   event c.base 35 (some ((c.frame+88),8)),
   event c.base 36 (some ((c.frame+16),8)),
   event c.base 37,
   event c.base 38 (some ((c.frame+72),8)),
   event c.base 39 (some ((c.a.state+1328),8)),
   event c.base 40 (some ((c.frame+56),8)),
   event c.base 41 (some ((c.a.state+1336),8)),
   event c.base 42 (some ((c.frame+64),8))]


def columnEvents (c : Call) : List Observation :=
  [event c.base 43 (some ((c.a.state+1352),8)),
   event c.base 44,
   event c.base 45 (some ((c.frame+40),8)),
   event c.base 46 (some ((c.a.state+1360),8)),
   event c.base 47,
   event c.base 48,
   event c.base 49]


def limitsEvents (c : Call) : List Observation :=
  [event c.base 50 (some ((c.frame+112),8)),
   event c.base 51 (some ((c.a.now),8)),
   event c.base 52 (some ((c.frame+96),8)),
   event c.base 53 (some ((c.a.state+840),8)),
   event c.base 54 (some ((c.frame+104),8)),
   event c.base 55]


theorem setupEvents (c : Call) (i : Nat) : prepareEvents c i =
    flagEvents c i ++ tableEvents c ++ columnEvents c ++ limitsEvents c := by rfl

end Libp2p.OnUnsubscribe.RISCV64
