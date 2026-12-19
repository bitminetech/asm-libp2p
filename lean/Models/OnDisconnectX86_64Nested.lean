import Models.OnDisconnectHistory
import Models.OnDisconnectX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def Call.inner (c : Call) (q : ConnClose.Request) : ConnClose.X86_64.Call :=
  ⟨c.close,⟨c.a.state,c.frame+40,c.a.actions,c.a.now,q⟩,c.frame-8,c.closeRet⟩

def closeState (c : Call) (q : ConnClose.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : Cpu, before (project c.a (byteView t.mem)) ∧ CloseSite c t ∧
    ConnClose.Inputs (c.inner q).a (byteView t.mem).read64 ∧
    (ConnClose.X86_64.result (c.inner q) t).2 (ConnClose.project (c.inner q).a (byteView u.mem)) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → (byteView u.mem).read8 x = (byteView t.mem).read8 x) ∧
    project c.a (byteView u.mem) = after

def CloseEnvironment (rights : Rights) (c : Call) (s : Cpu) (before : States c.a) (r : Round) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → CloseSite c t →
    before (project c.a (byteView t.mem)) →
    (byteView t.mem).read64 (c.frame+40) = 7#64 → (byteView t.mem).read64 (c.frame+48) = word (ConnClose.offset r.request) →
    ConnClose.X86_64.Entry rights (c.inner r.request) t ∧
    ∀ x, (c.inner r.request).owned x → c.nested x ∨ c.a.writes x

structure CloseRun (rights : Rights) (c : Call) (r : Round) (t : Cpu) (tr : ConnClose.X86_64.Report) (u : Cpu) : Prop where
  entry : ConnClose.X86_64.Entry rights (c.inner r.request) t
  site : CloseSite c t
  ran : ConnClose.X86_64.Execution rights (c.inner r.request) t tr u
  bound : ConnClose.X86_64.Bounded (c.inner r.request) tr


end Libp2p.OnDisconnect.X86_64
