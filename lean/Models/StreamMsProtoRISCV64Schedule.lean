import Models.StreamMsProtoRISCV64Contract
noncomputable section
namespace Libp2p.StreamMsProto.RISCV64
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
   event c.base 6,
   event c.base 7 (some (c.entry,8)),
   event c.base 8 (some (c.frame+32,8)),
   event c.base 9 (some (c.frame+40,8)),
   event c.base 10,
   event c.base 11,
   event c.base 12,
   event c.base 13]

def middleTrace (c : Call) : List Observation :=
  [event c.base 14 (some (c.frame+16,8)),
   event c.base 15 (some (c.frame+24,8)),
   event c.base 16 (some (c.frame+48,8)),
   event c.base 17 (some (c.frame+32,8)),
   event c.base 18 (some (c.frame+40,8)),
   event c.base 19 (some (c.frame+48,8)),
   event c.base 20,
   event c.base 21,
   event c.base 22]

def endTrace (c : Call) : List Observation :=
  [event c.base 23 (some (c.frame+8,8)),
   event c.base 24,
   event c.base 25]

def encodeTrace (c : Call) :=
  MsProtoPut.RISCV64.publicTrace c.codec (c.frame+32) (c.entry+8) c.buf c.q.slice
def events (c : Call) :=
  (firstTrace c, encodeTrace c, middleTrace c, StreamQueue.RISCV64.events c.queue, endTrace c)
def steps (c : Call) :=
  (firstTrace c).length + (encodeTrace c).length + (middleTrace c).length +
    (StreamQueue.RISCV64.events c.queue).length + (endTrace c).length
def Encoder (c : Call) (x y : Machine) :=
  MsProtoPut.RISCV64.Run x y c.codec (c.frame+32) (c.entry+8) c.buf (c.base+56) c.q.slice
def Path (c : Call) (s x y z w t : Machine) :=
  Segment c.base c.caller s (firstTrace c) x ∧ Encoder c x y ∧
  Segment c.base c.caller y (middleTrace c) z ∧ StreamQueue.RISCV64.Run c.queue z w ∧
  Segment c.base c.caller w (endTrace c) t
def Run (c : Call) (s t : Machine) := ∃ x y z w, Path c s x y z w t

end Libp2p.StreamMsProto.RISCV64
