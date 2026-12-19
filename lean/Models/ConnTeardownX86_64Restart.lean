import Models.ConnTeardownX86_64Lookup
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def upState (c : Call) (q : GossipPeerUp.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ RestartSite c t ∧
    GossipPeerUp.Inputs (byteView t.mem).read64 c.a.state (c.frame+64) q ∧
    project c.a (byteView (GossipPeerUp.X86_64.result c.restart t q)) = after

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

structure RestartEnvironment (rights : Rights) (c : Call) (s : Cpu) (before : States c.a) : Prop where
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
  entry : ∀ t : Cpu, Same c s t.mem → t.ms = none → RestartSite c t → handed c before (project c.a (byteView t.mem)) →
    GossipPeerUp.Valid c.a.q.up → GossipPeerUp.Inputs (byteView t.mem).read64 c.a.state (c.frame+64) c.a.q.up →
    GossipPeerUp.X86_64.Boundary rights c.restart t c.a.q.up ∧ ∀ x, GossipPeerUp.X86_64.owned t c.a.q.up x → c.nested x ∨ c.a.writes x

structure RestartRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : GossipPeerUp.X86_64.Boundary rights c.restart t c.a.q.up
  site : RestartSite c t
  ran : GossipPeerUp.X86_64.Run rights c.restart t u c.a.q.up
  bound : GossipPeerUp.X86_64.Bounded rights c.restart t c.a.q.up t u (GossipPeerUp.X86_64.route c.a.q.up) ((GossipPeerUp.X86_64.route c.a.q.up).map (GossipPeerUp.X86_64.budget c.a.q.up)).sum

def takeoverEvents (c : Call) :=
  replacementEvents c ++ scaleConstantEvents c ++ scaleIndexEvents c ++ commitIndexEvents c ++ directionBitsEvents c ++ commitFlagsEvents c ++ addressLoEvents c ++ addressHiEvents c ++ addressFamilyEvents c ++ restartArgsEvents c ++ restartCallEvents c

end Libp2p.ConnTeardown.X86_64
