import Models.PeerDownRISCV64Contract
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def prologue (c : Call) := [event c.base 0,event c.base 1 (some (c.frame+88,8))]
def lead (c : Call) : List Observation :=
  prologue c ++ [event c.base 2 (some ((c.frame+48),8)),
   event c.base 3 (some ((c.frame+56),8)),
   event c.base 4 (some ((c.frame+64),8)),
   event c.base 5 (some ((c.a.request+40),8)),
   event c.base 6,
   event c.base 7 (some ((c.frame+72),8)),
   event c.base 8]

def restore (c : Call) := [event c.base 71,event c.base 72 (some (c.frame+88,8)),event c.base 73,event c.base 74]

def ABI (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller

def prepareActionEvents (c : Call) : List Observation :=
  [event c.base 9,
   event c.base 10 (some (c.frame,8)),
   event c.base 11,
   event c.base 12 (some (c.frame+8,8)),
   event c.base 13 (some (c.frame+64,8)),
   event c.base 14,
   event c.base 15]

def reserved (c : Call) (p : Mapping) (t : Machine) :=
  ShellEvent.appendRecord (storeWord p) c.a.actions c.a.q.action t

def acceptedEvents (c : Call) := [event c.base 16]

def skippedEvents (c : Call) := [event c.base 16]

def publishEvents (c : Call) : List Observation :=
  [event c.base 17 (some (c.frame+64,8)),
   event c.base 18 (some (c.frame+72,8)),
   event c.base 19 (some (c.a.actions+16,8)),
   event c.base 20,
   event c.base 21,
   event c.base 22 (some (c.frame+56,8)),
   event c.base 23 (some (c.a.request,8)),
   event c.base 24 (some (c.a.peer,8)),
   event c.base 25,
   event c.base 26,
   event c.base 27 (some (c.a.record+16,8)),
   event c.base 28 (some (c.a.peer+16,8)),
   event c.base 29 (some (c.a.record+24,8))]

def copyJobEvents (c : Call) : List Observation :=
  [event c.base 30,
   event c.base 31 (some (c.frame,8)),
   event c.base 32 (some (c.frame+8,8)),
   event c.base 33 (some (c.frame+16,8)),
   event c.base 34 (some (c.frame+24,8)),
   event c.base 35 (some (c.frame+32,8)),
   event c.base 36 (some (c.frame+40,8)),
   event c.base 37,
   event c.base 38,
   event c.base 39,
   event c.base 40]

def unlinkEvents (c : Call) : List Observation :=
  [event c.base 41 (some (c.frame+48,8)),
   event c.base 42 (some (c.frame+56,8)),
   event c.base 43 (some (c.frame+72,8)),
   event c.base 44,
   event c.base 45 (some (c.a.peer+8,8)),
   event c.base 46 (some (c.a.peer+80,8)),
   event c.base 47 (some (c.a.peer+88,8))]

def disabledEvents (c : Call) := [event c.base 48 (some (c.a.state+920,8)),
    event c.base 49 (some (c.a.state+984,8)),
    event c.base 50]

def expiredEvents (c : Call) := [event c.base 48 (some (c.a.state+920,8)),
    event c.base 49 (some (c.a.state+984,8)),
    event c.base 50,
    event c.base 51]

def preserveEvents (c : Call) := [event c.base 48 (some (c.a.state+920,8)),
    event c.base 49 (some (c.a.state+984,8)),
    event c.base 50,
    event c.base 51]

def retainEvents (c : Call) := [event c.base 52 (some (c.a.request+8,8)),
   event c.base 53,
   event c.base 54 (some (c.a.peer+152,8)),
   event c.base 55 (some (c.a.peer,8)),
   event c.base 56,
   event c.base 57,
   event c.base 58,
   event c.base 59,
   event c.base 60,
   event c.base 61,
   event c.base 62 (some (c.a.peer,8)),
   event c.base 63]

def releaseJobEvents (c : Call) : List Observation :=
  [event c.base 64 (some (c.a.request+16,8)),
   event c.base 65,
   event c.base 66 (some (c.frame,8)),
   event c.base 67 (some (c.a.request+24,8)),
   event c.base 68,
   event c.base 69,
   event c.base 70]


end Libp2p.PeerDown.RISCV64
