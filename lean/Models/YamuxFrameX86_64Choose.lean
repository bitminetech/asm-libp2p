import Models.YamuxFrameHistory
import Models.YamuxFrameX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def chooseState (c : Call) (q : YamuxStream.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ ChooseSite c t ∧
    (byteView t.mem).read64 (c.frame+64) = YamuxStream.conn q ∧
    (byteView t.mem).read64 (c.frame+72) = q.stream.wire ∧
    (byteView t.mem).read64 (c.frame+80) = q.side ∧
    project c.a (byteView (YamuxStream.reference YamuxStream.X86_64.write (fun (m : Mem) a (w : BitVec 32) => m.writeSize .d a (w.setWidth 64)) c.a.state (c.frame+88) q t.mem)) = after

def Call.chooseArea (c : Call) (x : Word) :=
  c.nested x ∨ covers c.a.state c.a.extent x ∨ covers (c.frame+88) 8 x

def ChooseEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → ChooseSite c t →
    initial c.a (byteView s.mem) (project c.a (byteView t.mem)) →
    (byteView t.mem).read64 (c.frame+64) = YamuxStream.conn c.a.q.stream →
    (byteView t.mem).read64 (c.frame+72) = c.a.q.stream.stream.wire →
    (byteView t.mem).read64 (c.frame+80) = c.a.q.stream.side →
    YamuxStream.X86_64.Boundary rights c.choose t c.a.q.stream ∧ (∀ x, YamuxStream.X86_64.owned t c.a.q.stream x → c.chooseArea x) ∧
    (∀ x, YamuxStream.X86_64.scratch t x → c.nested x)

structure ChooseRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : YamuxStream.X86_64.Boundary rights c.choose t c.a.q.stream
  site : ChooseSite c t
  ran : YamuxStream.X86_64.Run rights c.choose t u c.a.q.stream
  bound : ∃ records, YamuxStream.X86_64.Observed rights c.choose t c.a.q.stream t u (YamuxStream.X86_64.route c.a.q.stream) records ∧
    (records.map YamuxStream.X86_64.Record.cost).sum ≤ 1450 + 26*c.a.q.stream.chain.length + 11*c.a.q.stream.stream.table.heads.length

end Libp2p.YamuxFrame.X86_64
