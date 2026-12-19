import Models.GossipPeerDownARM64Trace
import Proofs.GossipPeerDownARM64Memory
namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

structure Held (c : Call) (s t : State) : Prop where
  live : t.status = .Running
  stable : Stable c.owned s.mem t.mem
  state : ScoreMeshLeave.ARM64.retained t =
    ScoreMeshLeave.ARM64.retained {s with sp := c.frame}
  regs : ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)
  vectors : ∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → t.readVReg128 i = s.readVReg128 i

structure At (c : Call) (s t : State) (ip : Word) : Prop extends Held c s t where
  ipAt : t.pc = ip
  stack : t.sp = c.frame

structure Slots (c : Call) (s : State) (m : Memory) (cell topic count : Word) : Prop where
  fp : peek m c.frame = s.readReg64 .x29
  link : peek m (c.frame+8) = c.caller
  time : peek m (c.frame+24) = c.a.time
  cfg : peek m (c.frame+32) = c.a.scoring
  left : peek m (c.frame+40) = count
  cellAt : peek m (c.frame+48) = cell
  topicAt : peek m (c.frame+56) = topic

def spill0 (c : Call) (s : State) := poke s.mem (c.frame) (s.readReg64 .x29)
def spill1 (c : Call) (s : State) := poke (spill0 c s) (c.frame+8) (c.caller)
def spill2 (c : Call) (s : State) := poke (spill1 c s) (c.frame+24) (c.a.time)
def spill3 (c : Call) (s : State) := poke (spill2 c s) (c.frame+32) (c.a.scoring)
def spill4 (c : Call) (s : State) := poke (spill3 c s) (c.frame+40) (word c.a.q.rows.length)
def spill5 (c : Call) (s : State) := poke (spill4 c s) (c.frame+48) (c.a.cell)
def spill6 (c : Call) (s : State) := poke (spill5 c s) (c.frame+56) (c.a.topic)

theorem safe0 (e : Boundary c s) : Stable c.owned s.mem (spill0 c s) :=
  storeStable (x:=c.frame) e (unchanged s.mem c.owned) (.inl (.inl rfl)) (s.readReg64 .x29)
theorem safe1 (e : Boundary c s) : Stable c.owned s.mem (spill1 c s) :=
  storeStable (x:=c.frame+8) e (safe0 e) (.inl (.inr (.inl rfl))) (c.caller)
theorem safe2 (e : Boundary c s) : Stable c.owned s.mem (spill2 c s) :=
  storeStable (x:=c.frame+24) e (safe1 e) (.inl (.inr (.inr (.inl rfl)))) (c.a.time)
theorem safe3 (e : Boundary c s) : Stable c.owned s.mem (spill3 c s) :=
  storeStable (x:=c.frame+32) e (safe2 e) (.inl (.inr (.inr (.inr (.inl rfl))))) (c.a.scoring)
theorem safe4 (e : Boundary c s) : Stable c.owned s.mem (spill4 c s) :=
  storeStable (x:=c.frame+40) e (safe3 e) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (word c.a.q.rows.length)
theorem safe5 (e : Boundary c s) : Stable c.owned s.mem (spill5 c s) :=
  storeStable (x:=c.frame+48) e (safe4 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.a.cell)
theorem safe6 (e : Boundary c s) : Stable c.owned s.mem (spill6 c s) :=
  storeStable (x:=c.frame+56) e (safe5 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (c.a.topic)

structure Entered (c : Call) (s t : State) : Prop where
  held : Held c s t
  ip : t.pc = c.base-4176
  stack : t.sp = c.frame
  state : ptr t = c.a.state
  request : arg t = c.a.request
  flags : t.fpsr = s.fpsr
  memory : t.mem = spill6 c s
  link : t.readReg64 .lr = c.base+52

end Libp2p.GossipPeerDown.ARM64
