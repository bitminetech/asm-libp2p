import Models.MplexFrameHistory
import Models.MplexFrameX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

def resetState (c : Call) (count value : Word) (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ ResetSite c t ∧
    (byteView t.mem).read64 (c.frame+64) = value ∧
    (byteView t.mem).read64 (c.a.connection+1632) = count ∧
    project c.a (byteView (MuxRst.X86_64.referenceMemory t count (value.setWidth 32))) = after

def ResetEnvironment (c : Call) (s : Cpu) (before : States c.a) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → ResetSite c t →
    before (project c.a (byteView t.mem)) →
    (byteView t.mem).read64 (c.frame+64) = c.a.q.header+5 →
    MuxRst.X86_64.Entry c.reset t c.a.q.resets ((c.a.q.header+5 : Word).setWidth 32) ∧
    (byteView t.mem).read64 (c.a.connection+1632) = c.a.q.resets

structure ResetRun (c : Call) (t u : Cpu) : Prop where
  entry : MuxRst.X86_64.Entry c.reset t c.a.q.resets ((c.a.q.header+5 : Word).setWidth 32)
  site : ResetSite c t
  input : (byteView t.mem).read64 (c.frame+64) = c.a.q.header+5
  ran : MuxRst.X86_64.Run c.reset t c.a.q.resets u

end Libp2p.MplexFrame.X86_64
