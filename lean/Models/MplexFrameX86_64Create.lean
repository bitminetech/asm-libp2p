import Models.MplexFrameHistory
import Models.MplexFrameX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def createState (c : Call) (q : StreamNew.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ CreateSite c t ∧
    (byteView t.mem).read64 (c.frame+64) = StreamNew.conn q ∧
    (byteView t.mem).read64 (c.frame+72) = q.wire ∧
    (byteView t.mem).read64 (c.frame+80) = q.flags ∧
    project c.a (byteView (StreamNew.X86_64.result c.create t q)) = after

def Call.createArea (c : Call) (x : Word) :=
  c.nested x ∨ covers c.a.state c.a.extent x ∨ covers (c.frame+88) 8 x

def CreateEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → CreateSite c t →
    preparedState c.a (byteView s.mem) (project c.a (byteView t.mem)) →
    (byteView t.mem).read64 (c.frame+64) = StreamNew.conn c.a.q.stream →
    (byteView t.mem).read64 (c.frame+72) = c.a.q.stream.wire →
    (byteView t.mem).read64 (c.frame+80) = c.a.q.stream.flags →
    StreamNew.X86_64.Boundary rights c.create t c.a.q.stream ∧ (∀ x, StreamNew.X86_64.owned t c.a.q.stream x → c.createArea x)

structure CreateRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : StreamNew.X86_64.Boundary rights c.create t c.a.q.stream
  site : CreateSite c t
  ran : StreamNew.X86_64.Run rights c.create t u c.a.q.stream
  bound : StreamNew.X86_64.cost c.create t c.a.q.stream ≤ 1350 + 11*c.a.q.stream.table.heads.length

end Libp2p.MplexFrame.X86_64
