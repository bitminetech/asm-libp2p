import Models.GossipPeerDownRISCV64Contract
import Requirements.GossipPeerDownView
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def prologue (c : Call) := [event c.base 0,event c.base 1 (some (c.frame+56,8))]

def lead (c : Call) := prologue c ++
  [event c.base 2,
   event c.base 3 (some (c.frame+8,8)),
   event c.base 4,
   event c.base 5 (some (c.frame+16,8)),
   event c.base 6 (some (c.a.request+16,8)),
   event c.base 7 (some (c.frame+24,8)),
   event c.base 8 (some (c.a.request+24,8)),
   event c.base 9,
   event c.base 10 (some (c.frame+32,8)),
   event c.base 11 (some (c.a.request+32,8)),
   event c.base 12,
   event c.base 13 (some (c.frame+40,8)),
   event c.base 14]

def testCount (c : Call) :=
  [event c.base 15 (some (c.frame+24,8)),
   event c.base 16]

def testUsed (c : Call) (topic : Word) :=
  [event c.base 17 (some (c.frame+32,8)),
   event c.base 18 (some (c.frame+40,8)),
   event c.base 19 (some (topic,8)),
   event c.base 20]

def testJoined (c : Call) (cell : Word) :=
  [event c.base 21 (some (cell,8)),
   event c.base 22,
   event c.base 23]

def prepareLeave (c : Call) :=
  [event c.base 24 (some (c.frame+8,8)),
   event c.base 25 (some (c.frame+16,8)),
   event c.base 26]

def reload (c : Call) :=
  [event c.base 27 (some (c.frame+32,8)),
   event c.base 28 (some (c.frame+40,8))]

def release (c : Call) (topic : Word) := [event c.base 46 (some (topic,8))]

def countEvents (c : Call) (cell topic : Word) :=
  [event c.base 29 (some (cell,8)),
   event c.base 30,
   event c.base 31 (some (topic+312,8)),
   event c.base 32,
   event c.base 33 (some (topic+312,8)),
   event c.base 34,
   event c.base 35,
   event c.base 36 (some (topic+296,8)),
   event c.base 37,
   event c.base 38 (some (topic+296,8)),
   event c.base 39 (some (cell,8)),
   event c.base 40 (some (topic+8,8)),
   event c.base 41 (some (topic+288,8)),
   event c.base 42,
   event c.base 43,
   event c.base 44,
   event c.base 45]

def advance (c : Call) :=
  [event c.base 47,
   event c.base 48,
   event c.base 49 (some (c.frame+32,8)),
   event c.base 50 (some (c.frame+40,8)),
   event c.base 51 (some (c.frame+24,8)),
   event c.base 52,
   event c.base 53 (some (c.frame+24,8)),
   event c.base 54]

def restore (c : Call) := [event c.base 55,event c.base 56 (some (c.frame+56,8)),event c.base 57,event c.base 58]

def ABI (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller

def flagsAfter (r : Row) (old : Controls) :=
  if ScoreMeshLeave.charge .riscv64 r.leave.departure then
    ScoreMeshLeave.RISCV64.penaltyFlags r.leave.departure old
  else if ScoreMeshLeave.eligible r.leave.departure then
    ScoreMeshLeave.RISCV64.afterCompare r.leave.departure old
  else old

def rowFlags (old : Controls) (r : Row) :=
  if active r then if joined r then flagsAfter r old else old else old

end Libp2p.GossipPeerDown.RISCV64
