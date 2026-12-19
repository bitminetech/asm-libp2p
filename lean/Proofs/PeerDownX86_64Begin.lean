import Models.PeerDownX86_64Trace
import Proofs.PeerDownX86_64Memory
namespace Libp2p.PeerDown.X86_64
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

structure Slots (c : Call) (_s : Cpu) (m : Mem) : Prop where
  state : peek m (c.frame+48) = c.a.state
  request : peek m (c.frame+56) = c.a.request
  actions : peek m (c.frame+64) = c.a.actions
  peer : peek m (c.frame+72) = c.a.peer
  link : peek m (c.stack) = c.caller

def spill0 (c : Call) (s : Cpu) := poke s.mem (c.frame+48) (c.a.state)
def spill1 (c : Call) (s : Cpu) := poke (spill0 c s) (c.frame+56) (c.a.request)
def spill2 (c : Call) (s : Cpu) := poke (spill1 c s) (c.frame+64) (c.a.actions)
def spill3 (c : Call) (s : Cpu) := poke (spill2 c s) (c.frame+72) (c.a.peer)
def spill4 (c : Call) (s : Cpu) := poke (spill3 c s) (c.frame-8) (c.base+36)

theorem stackStore (e : Boundary rights c s) (h : Stable c.stackBytes s.mem m)
    (w : c.localWord x) (v : Word) : Stable c.stackBytes s.mem (poke m x v) :=
  h.word (p:=x) (v:=v) (fun b hb => e.slot _ w b hb)

theorem local0 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill0 c s) :=
  stackStore (x:=c.frame+48) e (unchanged s.mem c.stackBytes) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (c.a.state)
theorem safe0 (e : Boundary rights c s) : Stable c.owned s.mem (spill0 c s) :=
  storeStable (x:=c.frame+48) e (unchanged s.mem c.owned) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.a.state)
theorem local1 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill1 c s) :=
  stackStore (x:=c.frame+56) e (local0 e) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (c.a.request)
theorem safe1 (e : Boundary rights c s) : Stable c.owned s.mem (spill1 c s) :=
  storeStable (x:=c.frame+56) e (safe0 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.a.request)
theorem local2 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill2 c s) :=
  stackStore (x:=c.frame+64) e (local1 e) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (c.a.actions)
theorem safe2 (e : Boundary rights c s) : Stable c.owned s.mem (spill2 c s) :=
  storeStable (x:=c.frame+64) e (safe1 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.a.actions)
theorem local3 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill3 c s) :=
  stackStore (x:=c.frame+72) e (local2 e) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (c.a.peer)
theorem safe3 (e : Boundary rights c s) : Stable c.owned s.mem (spill3 c s) :=
  storeStable (x:=c.frame+72) e (safe2 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (c.a.peer)
theorem local4 (e : Boundary rights c s) : Stable c.stackBytes s.mem (spill4 c s) :=
  stackStore (x:=c.frame-8) e (local3 e) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) (c.base+36)
theorem safe4 (e : Boundary rights c s) : Stable c.owned s.mem (spill4 c s) :=
  storeStable (x:=c.frame-8) e (safe3 e) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (c.base+36)

structure Entered (c : Call) (s t : Cpu) : Prop where
  held : Held c s t
  ip : t.rip = c.base-36992
  stack : t.regs.rsp = (c.frame-8)
  state : ptr t = c.a.state
  request : arg t = c.a.request
  flags : t.mxcsr = s.mxcsr
  memory : t.mem = spill4 c s

end Libp2p.PeerDown.X86_64
