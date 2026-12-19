import Proofs.CtlPruneARM64Decode
import Models.CtlPruneARM64Walk
import Proofs.CtlPruneBytes

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


structure Looking (c : Call) (s t : State) (pos : Nat) (pc : Word) : Prop extends
    At c s t pc pos (fields c.a.q) where
  fresh : Inputs c.a t.mem.read64 t.mem.read8

structure Tracking (c : Call) (s t : State) (pos i : Nat) (pc : Word) : Prop extends
    Looking c s t pos pc where
  cell : t.readReg64 .x0 = c.a.cell i
  topic : t.readReg64 .x1 = c.a.topic i
  size : t.readReg64 .x4 = (fields c.a.q).size
  src : t.readReg64 .x5 = c.a.cursor (fields c.a.q).start
  count : t.readReg64 .x6 = word (c.a.q.count - i)

structure Comparing (c : Call) (s t : State) (pos i j : Nat) : Prop extends
    Tracking c s t pos i (c.base+292) where
  text : t.readReg64 .x2 = c.a.topic i+32
  index : t.readReg64 .x3 = word j

def selectedPC (c : Call) : Option Nat → Word
  | none => c.base+408
  | some _ => c.base+340

structure LocatedRow (c : Call) (s t : State) (pos : Nat) (o : Option Nat) : Prop extends
    Looking c s t pos (selectedPC c o) where
  placed : ∀ i, o = some i → t.readReg64 .x0 = c.a.cell i ∧ t.readReg64 .x1 = c.a.topic i

variable {pos i j : Nat}

end Libp2p.CtlPrune.ARM64
