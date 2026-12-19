import Models.GossipPeerDownX86_64Trace
import Proofs.GossipPeerDownX86_64Memory
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

structure Held (c : Call) (s t : Cpu) : Prop where
  live : t.ms = none
  stable : Stable c.owned s.mem t.mem
  saved : ScoreMeshLeave.X86_64.saved t = ScoreMeshLeave.X86_64.saved s

structure At (c : Call) (s t : Cpu) (ip : Word) : Prop extends Held c s t where
  ipAt : t.rip = ip
  stack : t.regs.rsp = c.frame

structure Slots (c : Call) (_s : Cpu) (m : Mem) (cell topic count : Word) : Prop where
  link : peek m c.stack = c.caller
  time : peek m (c.frame+8) = c.a.time
  cfg : peek m (c.frame+16) = c.a.scoring
  left : peek m (c.frame+24) = count
  cellAt : peek m (c.frame+32) = cell
  topicAt : peek m (c.frame+40) = topic

def spill0 (c : Call) (s : Cpu) := poke s.mem (c.frame+8) (c.a.time)
def spill1 (c : Call) (s : Cpu) := poke (spill0 c s) (c.frame+16) (c.a.scoring)
def spill2 (c : Call) (s : Cpu) := poke (spill1 c s) (c.frame+24) (word c.a.q.rows.length)
def spill3 (c : Call) (s : Cpu) := poke (spill2 c s) (c.frame+32) (c.a.cell)
def spill4 (c : Call) (s : Cpu) := poke (spill3 c s) (c.frame+40) (c.a.topic)
def spill5 (c : Call) (s : Cpu) := poke (spill4 c s) (c.frame-8) (c.base+63)

theorem safe0 (e : Boundary rights c s) : Stable c.owned s.mem (spill0 c s) :=
  storeStable (x:=c.frame+8) e (unchanged s.mem c.owned) (.inl (.inl rfl)) (c.a.time)
theorem safe1 (e : Boundary rights c s) : Stable c.owned s.mem (spill1 c s) :=
  storeStable (x:=c.frame+16) e (safe0 e) (.inl (.inr (.inl rfl))) (c.a.scoring)
theorem safe2 (e : Boundary rights c s) : Stable c.owned s.mem (spill2 c s) :=
  storeStable (x:=c.frame+24) e (safe1 e) (.inl (.inr (.inr (.inl rfl)))) (word c.a.q.rows.length)
theorem safe3 (e : Boundary rights c s) : Stable c.owned s.mem (spill3 c s) :=
  storeStable (x:=c.frame+32) e (safe2 e) (.inl (.inr (.inr (.inr (.inl rfl))))) (c.a.cell)
theorem safe4 (e : Boundary rights c s) : Stable c.owned s.mem (spill4 c s) :=
  storeStable (x:=c.frame+40) e (safe3 e) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (c.a.topic)
theorem safe5 (e : Boundary rights c s) : Stable c.owned s.mem (spill5 c s) :=
  storeStable (x:=c.frame-8) e (safe4 e) (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))) (c.base+63)

structure Entered (c : Call) (s t : Cpu) : Prop where
  held : Held c s t
  ip : t.rip = c.base-4112
  stack : t.regs.rsp = (c.frame-8)
  state : ptr t = c.a.state
  request : arg t = c.a.request
  flags : t.mxcsr = s.mxcsr
  memory : t.mem = spill5 c s

end Libp2p.GossipPeerDown.X86_64
