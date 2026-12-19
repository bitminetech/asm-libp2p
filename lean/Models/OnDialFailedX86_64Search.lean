import Models.OnDialFailedHistory
import Models.OnDialFailedX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.OnDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


structure TableInput (c : Call) (t : Cpu) : Prop where
  handle : (fun a => t.mem.readSize .q a) c.a.input = c.a.q.lookup.handle
  header : ∀ n, n + 8 ≤ c.a.extent →
    (fun a => t.mem.readSize .q a) (c.a.state + word n) = c.a.q.lookup.header n
  candidate : Slot.low32 c.a.q.lookup.handle < Slot.countWord (Conn.slotTable c.a.q.lookup.geometry) →
    (fun a => t.mem.readSize .q a) (c.a.state + Slot.offsetWord (Conn.slotTable c.a.q.lookup.geometry) c.a.q.lookup.handle) =
      c.a.q.lookup.header (Slot.offsetWord (Conn.slotTable c.a.q.lookup.geometry) c.a.q.lookup.handle).toNat

def SearchEnvironment (c : Call) (s : Cpu) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → SearchSite c t →
    initial c.a (byteView s.mem) (project c.a (byteView t.mem)) →
    Conn.X86_64.Entry c.search t c.a.extent c.a.q.lookup.geometry ∧ TableInput c t ∧
    ∀ x, MplexHeader.Span (Conn.X86_64.privateStack t) 64 x → c.nested x

structure SearchRun (c : Call) (t u : Cpu) : Prop where
  entry : Conn.X86_64.Entry c.search t c.a.extent c.a.q.lookup.geometry
  site : SearchSite c t
  input : TableInput c t
  ran : Conn.X86_64.Run c.search t c.a.q.lookup.geometry u


end Libp2p.OnDialFailed.X86_64
