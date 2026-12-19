import Models.ConnTeardownRISCV64Lookup
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def Call.up (c : Call) (q : GossipPeerUp.Request) : GossipPeerUp.RISCV64.Call :=
  ⟨c.restart,c.a.state,c.frame+64,c.frame,c.restartRet,q⟩

def upState (c : Call) (p : Mapping) (q : GossipPeerUp.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ RestartSite c t ∧
    GossipPeerUp.Inputs (view p t).read64 c.a.state (c.frame+64) q ∧
    project c.a (view p (GossipPeerUp.RISCV64.result (c.up q) p t)) = after

def indexed (c : Call) (before : States c.a) :=
  writeState c.a before (c.a.peer+8) (word (newIndex c.a.q))
def directed (c : Call) (before : States c.a) :=
  writeState c.a (indexed c before) (c.a.peer+72) (direction c.a.q)
def lowPart (c : Call) (before : States c.a) :=
  writeState c.a (directed c before) (c.a.peer+96) c.a.q.replacement.ipLow
def highPart (c : Call) (before : States c.a) :=
  writeState c.a (lowPart c before) (c.a.peer+104) c.a.q.replacement.ipHigh
def handed (c : Call) (before : States c.a) :=
  handoff (writeState c.a) c.a.peer (newIndex c.a.q) (direction c.a.q) c.a.q.replacement before

structure RestartEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) : Prop where
  table : ∀ m, before (project c.a m) → m.read64 (c.a.state+1296) = word c.a.q.connections
  flags : ∀ m, indexed c before (project c.a m) →
    m.read64 (c.a.other+8) = c.a.q.replacement.flags ∧ m.read64 (c.a.peer+72) = c.a.q.peerFlags
  low : ∀ m, directed c before (project c.a m) → m.read64 (c.a.other+48) = c.a.q.replacement.ipLow
  high : ∀ m, lowPart c before (project c.a m) → m.read64 (c.a.other+56) = c.a.q.replacement.ipHigh
  family : ∀ m, highPart c before (project c.a m) → m.read64 (c.a.other+32) = c.a.q.replacement.family
  fields : ∀ m, handed c before (project c.a m) →
    m.read64 (c.a.state+1328) = word c.a.q.peers ∧ m.read64 (c.a.state+1176) = word c.a.q.up.width ∧
    m.read64 (c.a.state+1480) = word c.a.q.up.rings ∧ m.read64 (c.a.state+1296) = word c.a.q.connections ∧
    m.read64 (c.a.state+1160) = c.a.q.up.stream.offer.v12 ∧ m.read64 (c.a.state+1208) = c.a.q.up.stream.offer.v13
  entry : ∀ t : Machine, Stable p s t → Same c p s t → RestartSite c t → handed c before (project c.a (view p t)) →
    GossipPeerUp.Valid c.a.q.up → GossipPeerUp.Inputs (view p t).read64 c.a.state (c.frame+64) c.a.q.up →
    GossipPeerUp.RISCV64.Boundary (c.up c.a.q.up) p t ∧ ∀ x, (c.up c.a.q.up).owned x → c.nested x ∨ c.a.writes x

structure RestartRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : GossipPeerUp.RISCV64.Boundary (c.up c.a.q.up) p t
  site : RestartSite c t
  ran : GossipPeerUp.RISCV64.Run (c.up c.a.q.up) p t u
  bound : ((GossipPeerUp.RISCV64.route (c.up c.a.q.up)).map (GossipPeerUp.RISCV64.cost (c.up c.a.q.up))).sum ≤ ((GossipPeerUp.RISCV64.route (c.up c.a.q.up)).map (GossipPeerUp.RISCV64.budget (c.up c.a.q.up))).sum

def takeoverEvents (c : Call) :=
  replacementEvents c ++ scaleConstantEvents c ++ scaleIndexEvents c ++ commitIndexEvents c ++ directionBitsEvents c ++ commitFlagsEvents c ++ addressLoEvents c ++ addressHiEvents c ++ addressFamilyEvents c ++ restartArgsEvents c ++ restartCallEvents c

end Libp2p.ConnTeardown.RISCV64
