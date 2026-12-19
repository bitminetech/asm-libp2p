import Models.ConnCloseHistory
import Models.ConnCloseX86_64Sites
import Models.ConnCloseX86_64Handle
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def sendState (c : Call) (q : ConnSendClose.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ SendSite c t ∧
    ConnSendClose.Inputs (byteView t.mem).read64 c.a.connection c.a.actions (c.frame+48) q ∧
    project c.a (byteView (ConnSendClose.X86_64.result t q)) = after

structure SendEnvironment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  fields : ∀ m, marked c s (project c.a m) →
    m.read64 (c.a.connection+8) = c.a.q.send.flags ∧
    m.read64 c.a.actions = word c.a.q.send.extent ∧
    m.read64 (c.a.actions+8) = word c.a.q.send.offset ∧
    m.read64 (c.a.actions+16) = word c.a.q.send.count
  entry : ∀ t : Cpu, Same c s t.mem → t.ms = none → SendSite c t → marked c s (project c.a (byteView t.mem)) →
    ConnSendClose.Valid c.a.q.send →
    ConnSendClose.Inputs (byteView t.mem).read64 c.a.connection c.a.actions (c.frame+48) c.a.q.send →
    ConnSendClose.X86_64.Boundary rights c.send t c.a.q.send ∧ ∀ x, ConnSendClose.X86_64.owned t c.a.q.send x → c.nested x ∨ c.a.writes x

structure SendRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : ConnSendClose.X86_64.Boundary rights c.send t c.a.q.send
  site : SendSite c t
  ran : ConnSendClose.X86_64.Run rights c.send t u c.a.q.send
  bound : (ConnSendClose.X86_64.events c.send t c.a.q.send).length ≤ 23


end Libp2p.ConnClose.X86_64
