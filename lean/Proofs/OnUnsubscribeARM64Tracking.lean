import Proofs.OnUnsubscribeARM64Begin
import Models.OnUnsubscribeARM64Walk

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Looking (c : Call) (s t : State) (pc : Word) : Prop extends
    At c s t pc where
  fresh : Inputs c.a t.mem.read64 t.mem.read8
  untouched : Untouched c.a s.mem t.mem

structure Starting (c : Call) (s t : State) : Prop extends
    Looking c s t (c.base+16) where
  eventPtr : t.readReg64 .x0 = c.a.input
  statePtr : t.readReg64 .x1 = c.a.state

structure Tracking (c : Call) (s t : State) (i : Nat) (pc : Word) : Prop extends
    Looking c s t pc where
  cell : t.readReg64 .x0 = word i
  topic : t.readReg64 .x1 = c.a.topic i
  size : t.readReg64 .x4 = word c.a.q.name.length
  src : t.readReg64 .x5 = c.a.source
  count : t.readReg64 .x6 = word (c.a.q.count - i)

structure Comparing (c : Call) (s t : State) (i j : Nat) : Prop extends
    Tracking c s t i (c.base+72) where
  text : t.readReg64 .x2 = c.a.topic i+32
  index : t.readReg64 .x3 = word j

def selectedPC (c : Call) : Option Nat → Word
  | none => c.base+392
  | some _ => c.base+120

structure LocatedRow (c : Call) (s t : State) (o : Option Nat) : Prop extends
    Looking c s t (selectedPC c o) where
  placed : ∀ i, o = some i → t.readReg64 .x0 = word i ∧ t.readReg64 .x1 = c.a.topic i

variable {i j : Nat}

end Libp2p.OnUnsubscribe.ARM64
