import Models.StreamMsOutRISCV64Contract
noncomputable section
namespace Libp2p.StreamMsOut.RISCV64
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
   event c.base 5 (some (c.key+8,8)),
   event c.base 6 (some (c.frame+32,8)),
   event c.base 7 (some (c.frame+40,8)),
   event c.base 8,
   event c.base 9,
   event c.base 10,
   event c.base 11]

def middleTrace (c : Call) : List Observation :=
  [event c.base 12 (some (c.frame+16,8)),
   event c.base 13 (some (c.frame+24,8)),
   event c.base 14 (some (c.frame+48,8)),
   event c.base 15 (some (c.frame+32,8)),
   event c.base 16 (some (c.frame+40,8)),
   event c.base 17 (some (c.frame+48,8)),
   event c.base 18,
   event c.base 19,
   event c.base 20]

def endTrace (c : Call) : List Observation :=
  [event c.base 21 (some (c.frame+8,8)),
   event c.base 22,
   event c.base 23]

def encodeTrace (c : Call) :=
  MsPut.RISCV64.publicTrace c.codec (c.frame+32) (c.src) c.buf c.q.slice
def events (c : Call) :=
  (firstTrace c, encodeTrace c, middleTrace c, StreamQueue.RISCV64.events c.queue, endTrace c)
def steps (c : Call) :=
  (firstTrace c).length + (encodeTrace c).length + (middleTrace c).length +
    (StreamQueue.RISCV64.events c.queue).length + (endTrace c).length
def Encoder (c : Call) (x y : Machine) :=
  MsPut.RISCV64.Run x y c.codec (c.frame+32) (c.src) c.buf (c.base+48) c.q.slice
def Path (c : Call) (s x y z w t : Machine) :=
  Segment c.base c.caller s (firstTrace c) x ∧ Encoder c x y ∧
  Segment c.base c.caller y (middleTrace c) z ∧ StreamQueue.RISCV64.Run c.queue z w ∧
  Segment c.base c.caller w (endTrace c) t
def Run (c : Call) (s t : Machine) := ∃ x y z w, Path c s x y z w t

end Libp2p.StreamMsOut.RISCV64
