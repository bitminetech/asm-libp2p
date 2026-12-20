import Models.YamuxFrameHistory
import Models.YamuxFrameX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def Call.inner (c : Call) (q : MuxError.Request) : MuxError.X86_64.Call :=
  ⟨c.fail,⟨c.a.state,c.a.input,c.a.actions,c.a.now,q⟩,c.frame-8,c.failRet⟩

def failState (c : Call) (q : MuxError.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : Cpu, before (project c.a (byteView t.mem)) ∧ FailSite c t ∧
    MuxError.Inputs (c.inner q).a (byteView t.mem).read64 ∧
    (MuxError.X86_64.result (c.inner q) t).2 (MuxError.project (c.inner q).a (byteView u.mem)) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → (byteView u.mem).read8 x = (byteView t.mem).read8 x) ∧
    project c.a (byteView u.mem) = after

def FailEnvironment (rights : Rights) (c : Call) (s : Cpu) (before : States c.a) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → FailSite c t →
    before (project c.a (byteView t.mem)) →
    (byteView t.mem).read64 c.a.input = word (MuxError.offset c.a.q.error) →
    MuxError.X86_64.Entry rights (c.inner c.a.q.error) t ∧
    ∀ x, (c.inner c.a.q.error).owned x → c.nested x ∨ c.a.writes x

structure FailRun (rights : Rights) (c : Call) (t : Cpu) (tr : MuxError.X86_64.Report) (u : Cpu) : Prop where
  entry : MuxError.X86_64.Entry rights (c.inner c.a.q.error) t
  site : FailSite c t
  ran : MuxError.X86_64.Execution rights (c.inner c.a.q.error) t tr u
  bound : MuxError.X86_64.Bounded (c.inner c.a.q.error) tr


end Libp2p.YamuxFrame.X86_64
