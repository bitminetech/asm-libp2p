import Models.PeerDownARM64Trace
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


def choice (c : Call) :=
  if retained c.a.q then preserveEvents c
  else if c.a.q.departure.scoring = 0 then disabledEvents c else expiredEvents c

def CloseRun (c : Call) (t a b m z u : State) :=
  Segment c.base t (unlinkEvents c) a ∧
  Segment c.base a (choice c) b ∧
  (if retained c.a.q then m = b ∧ Segment c.base b (retainEvents c) z
   else Segment c.base b (releaseJobEvents c) m ∧
     PeerRelease.ARM64.Run (c.base-57824) m z c.a.q.release) ∧
  Segment c.base z (restore c) u

def CloseEntry (c : Call) (m : State) :=
  ¬retained c.a.q → PeerRelease.ARM64.CallBoundary (c.base-57824) m c.a.q.release ∧ (ptr m = c.work ∧ arg m = c.a.child.cell ∧ m.readReg64 .x2 = c.a.peer)

def CloseValue (c : Call) (t a b m u : State) :=
  a.mem = detach poke c.a.peer t.mem ∧ b.mem = a.mem ∧
  (if retained c.a.q then m = b else m.mem = (poke b.mem (c.frame+48) (word c.a.q.release.count))) ∧
  u.mem = reference poke (fun n r a q => PeerRelease.reference Memory.write32 poke r a q n) c.a.peer c.a.child.cell c.a.q m.mem ∧
  ptr u = 0 ∧ u.fpsr = t.fpsr


end Libp2p.PeerDown.ARM64
