import Models.StreamQueueRISCV64Contract
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)


def copyTrace (step : Word → Word → List Observation) (a d : Word) : Nat → List Observation
  | 0 => []
  | n+1 => step a d ++ copyTrace step (a+1) (d+1) n

def startTrace (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame+24,8)),
   event c.base 2 (some (c.key+8,8)),
   event c.base 3]
def saveTrace (c : Call) : List Observation :=
  [event c.base 4 (some (c.frame,8)),
   event c.base 5 (some (c.frame+8,8)),
   event c.base 6 (some (c.frame+16,8)),
   event c.base 7]
def checkTrace (c : Call) : List Observation :=
  [event c.base 8 (some (c.frame,8)),
   event c.base 9 (some (c.frame+8,8)),
   event c.base 10 (some (c.frame+16,8)),
   event c.base 11 (some (c.key,8)),
   event c.base 12]
def inspectTrace (c : Call) : List Observation :=
  [event c.base 13 (some (c.key+16,8)),
   event c.base 14,
   event c.base 15 (some (c.key+8,8)),
   event c.base 16 (some (slot c.state c.q+96,8)),
   event c.base 17 (some (slot c.state c.q+104,8)),
   event c.base 18,
   event c.base 19]
def headTrace (c : Call) : List Observation :=
  [event c.base 20 (some (slot c.state c.q+88,8)),
   event c.base 21]
def tailTrace (c : Call) (t : Nat) : List Observation :=
  [event c.base 22,
   event c.base 23 (some (c.state+word t,8))]
def commitTrace (c : Call) : List Observation :=
  [event c.base 24 (some (slot c.state c.q+96,8)),
   event c.base 25,
   event c.base 26 (some (slot c.state c.q+104,8)),
   event c.base 27,
   event c.base 28]
def copyStep (c : Call) (a d : Word) : List Observation :=
  [event c.base 29 (some (a,1)),
   event c.base 30 (some (d,1)),
   event c.base 31,
   event c.base 32,
   event c.base 33,
   event c.base 34]
def okTrace (c : Call) : List Observation :=
  [event c.base 35,
   event c.base 36]
def failTrace (c : Call) : List Observation :=
  [event c.base 37]
def endTrace (c : Call) : List Observation :=
  [event c.base 38 (some (c.frame+24,8)),
   event c.base 39,
   event c.base 40]

def allocTrace (c : Call) := GSAlloc.RISCV64.events c.alloc
def firstTrace (c : Call) :=
  startTrace c ++ saveTrace c
def emptyTrace (c : Call) :=
  startTrace c ++ okTrace c
def attachTrace (c : Call) :=
  match c.q.tail with
  | none => headTrace c
  | some t => tailTrace c t
def bodyTrace (c : Call) :=
  copyTrace (copyStep c) (c.src) (dst c.state c.q) c.q.count
def middleTrace (c : Call) :=
  checkTrace c ++
    (if c.q.offset = 0 then failTrace c else
      inspectTrace c ++ attachTrace c ++ commitTrace c ++
        bodyTrace c ++ okTrace c)
def events (c : Call) :=
  (if c.q.count = 0 then emptyTrace c else
    firstTrace c ++ allocTrace c ++ middleTrace c) ++ endTrace c

def Run (c : Call) (s t : Machine) :=
  ∃ v, (if c.q.count = 0 then Segment c.base c.caller s (emptyTrace c) v else
    ∃ u w, Segment c.base c.caller s (firstTrace c) u ∧
      GSAlloc.RISCV64.Run c.alloc u w ∧ Segment c.base c.caller w (middleTrace c) v) ∧
    Segment c.base c.caller v (endTrace c) t

end Libp2p.StreamQueue.RISCV64
