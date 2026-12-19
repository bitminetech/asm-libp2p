import Models.OnDisconnectHistory
import Models.OnDisconnectX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


structure TableInput (c : Call) (t : Cpu) : Prop where
  handle : (fun a => t.mem.readSize .q a) c.a.input = c.a.q.handle
  header : ∀ n, n + 8 ≤ c.a.extent →
    (fun a => t.mem.readSize .q a) (c.a.state + word n) = c.a.q.headers n
  candidate : Slot.low32 c.a.q.handle < Slot.countWord (Peer.slotTable c.a.q.peers) →
    (fun a => t.mem.readSize .q a) (c.a.state + Slot.offsetWord (Peer.slotTable c.a.q.peers) c.a.q.handle) =
      c.a.q.headers (Slot.offsetWord (Peer.slotTable c.a.q.peers) c.a.q.handle).toNat

def SearchEnvironment (c : Call) (s : Cpu) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → SearchSite c t →
    initial c.a (byteView s.mem) (project c.a (byteView t.mem)) →
    Peer.X86_64.Entry c.search t c.a.extent c.a.q.peers ∧ TableInput c t ∧
    ∀ x, MplexHeader.Span (Peer.X86_64.privateStack t) 96 x → c.nested x

structure SearchRun (c : Call) (t u : Cpu) : Prop where
  entry : Peer.X86_64.Entry c.search t c.a.extent c.a.q.peers
  site : SearchSite c t
  input : TableInput c t
  ran : Peer.X86_64.Run c.search t c.a.q.peers u


end Libp2p.OnDisconnect.X86_64
