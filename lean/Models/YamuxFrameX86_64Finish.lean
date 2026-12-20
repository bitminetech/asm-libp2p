import Models.YamuxFramePacket
import Models.YamuxFrameX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def finishState (c : Call) (q : MuxEndFrame.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ FinishFrameSite c t ∧
    EndPacket q c.frame (byteView t.mem) ∧ project c.a (byteView (MuxEndFrame.X86_64.result c.finishFrame t q)) = after

def FinishEnvironment (rights : Rights) (c : Call) (s : Cpu) (before : States c.a) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → FinishFrameSite c t →
    before (project c.a (byteView t.mem)) →
    EndPacket c.a.q.finish c.frame (byteView t.mem) →
    MuxEndFrame.X86_64.Boundary rights c.finishFrame t c.a.q.finish ∧ (∀ x, MuxEndFrame.X86_64.owned t c.a.q.finish x → c.nested x ∨ c.a.writes x)

structure FinishRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : MuxEndFrame.X86_64.Boundary rights c.finishFrame t c.a.q.finish
  site : FinishFrameSite c t
  input : EndPacket c.a.q.finish c.frame (byteView t.mem)
  ran : MuxEndFrame.X86_64.Run rights c.finishFrame t u c.a.q.finish
  bound : ∃ records, MuxEndFrame.X86_64.Traced rights c.finishFrame t u c.a.q.finish records ∧
    (MuxEndFrame.X86_64.entry c.finishFrame t c.a.q.finish).length + records.cost +
      (MuxEndFrame.X86_64.resume c.finishFrame c.a.q.finish).length + (MuxEndFrame.X86_64.exitPath c.finishFrame t).length ≤ 2100 + 942*c.a.q.finish.kill.reset.nodes.length

end Libp2p.YamuxFrame.X86_64
