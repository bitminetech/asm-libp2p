import Models.StreamProposeRISCV64Contract
noncomputable section
namespace Libp2p.StreamPropose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def firstTrace (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame+8,8)),
   event c.base 2 (some (c.key,8)),
   event c.base 3 (some (c.frame+16,8)),
   event c.base 4 (some (c.frame+24,8)),
   event c.base 5,
   event c.base 6 (some (c.stream+288,8)),
   event c.base 7]

def selectTrace (c : Call) : List Observation :=
  [event c.base 8,
   event c.base 9,
   event c.base 10,
   event c.base 11]

def middleTrace (c : Call) : List Observation :=
  [event c.base 12 (some (c.frame+16,8)),
   event c.base 13,
   event c.base 14 (some (c.frame+32,8)),
   event c.base 15,
   event c.base 16,
   event c.base 17]

def jumpTrace (c : Call) : List Observation :=
  [event c.base 18]

def appTrace (c : Call) : List Observation :=
  [event c.base 19 (some (c.stream+304,8)),
   event c.base 20,
   event c.base 21,
   event c.base 22,
   event c.base 23 (some (c.frame+32,8)),
   event c.base 24,
   event c.base 25]

def endTrace (c : Call) : List Observation :=
  [event c.base 26 (some (c.frame+8,8)),
   event c.base 27,
   event c.base 28]

def selectorTrace (c : Call) := GsProposal.RISCV64.publicTrace c.selector c.q.version
def events (c : Call) :=
  (firstTrace c, if c.q.proposals = 0 then
    Sum.inl (selectTrace c, selectorTrace c, middleTrace c, StreamMsOut.RISCV64.events c.gossip, jumpTrace c)
    else Sum.inr (appTrace c, StreamMsProto.RISCV64.events c.app), endTrace c)
def steps (c : Call) :=
  (firstTrace c).length + (endTrace c).length +
    if c.q.proposals = 0 then (selectTrace c).length + (selectorTrace c).length + (middleTrace c).length +
      StreamMsOut.RISCV64.steps c.gossip + (jumpTrace c).length
    else (appTrace c).length + StreamMsProto.RISCV64.steps c.app
def Path (c : Call) (t u : Machine) :=
  if c.q.proposals = 0 then ∃ x y z w,
      Segment c.base c.caller t (selectTrace c) x ∧
      GsProposal.RISCV64.Retires c.selector x (selectorTrace c) y ∧
      Segment c.base c.caller y (middleTrace c) z ∧
      StreamMsOut.RISCV64.Run c.gossip z w ∧
      Segment c.base c.caller w (jumpTrace c) u
  else ∃ z, Segment c.base c.caller t (appTrace c) z ∧ StreamMsProto.RISCV64.Run c.app z u
def Run (c : Call) (s t : Machine) := ∃ v u, Segment c.base c.caller s (firstTrace c) v ∧
  Path c v u ∧ Segment c.base c.caller u (endTrace c) t

end Libp2p.StreamPropose.RISCV64
