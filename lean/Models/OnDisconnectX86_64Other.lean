import Models.OnDisconnectHistory
import Models.OnDisconnectX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

def otherRights (rights : Rights) : PeerOther.X86_64.Rights := ⟨rights.read,rights.write,rights.execute⟩


structure OtherEnvironment (rights : Rights) (c : Call) (s : Cpu) (before : States c.a) (r : Round) : Prop where
  entry : ∀ t : Cpu, Same c s t.mem → t.ms = none → OtherSite c t →
    before (project c.a (byteView t.mem)) →
    (byteView t.mem).read64 (c.frame+64) = index c.a.q →
    (byteView t.mem).read64 (c.frame+72) = word (first c.a.q) → PeerOther.X86_64.Boundary (otherRights rights) c.other t c.a.extent c.a.q.connections (first c.a.q) r.entries

structure OtherRun (rights : Rights) (c : Call) (r : Round) (t u : Cpu) : Prop where
  entry : PeerOther.X86_64.Boundary (otherRights rights) c.other t c.a.extent c.a.q.connections (first c.a.q) r.entries
  site : OtherSite c t
  key : (byteView t.mem).read64 (c.frame+64) = index c.a.q
  ran : PeerOther.X86_64.Run (otherRights rights) c.other t u c.a.q.connections (first c.a.q) r.entries
  bound : (PeerOther.X86_64.events c.other t c.a.q.connections (first c.a.q) r.entries).length ≤ 11 * (r.entries.length + 1) + 7

end Libp2p.OnDisconnect.X86_64
