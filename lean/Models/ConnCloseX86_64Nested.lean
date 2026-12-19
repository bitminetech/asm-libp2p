import Models.ConnCloseHistory
import Models.ConnCloseX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def Call.inner (c : Call) (q : ConnTeardown.Request) : ConnTeardown.X86_64.Call :=
  ⟨c.teardown,{c.a.teardown c.frame with q := q},c.frame-8,c.teardownRet⟩

def closeState (c : Call) (q : ConnTeardown.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : Cpu, before (project c.a (byteView t.mem)) ∧ TeardownSite c t ∧
    ConnTeardown.Inputs (c.inner q).a (byteView t.mem).read64 ∧
    (ConnTeardown.X86_64.result (c.inner q) t).2 (ConnTeardown.project (c.inner q).a (byteView u.mem)) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → (byteView u.mem).read8 x = (byteView t.mem).read8 x) ∧
    project c.a (byteView u.mem) = after

def TeardownEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → TeardownSite c t →
    initial c.a (byteView s.mem) (project c.a (byteView t.mem)) →
    (byteView t.mem).read64 c.a.input = c.a.q.close.reason →
    (byteView t.mem).read64 (c.a.input+8) = word (ConnTeardown.conn c.a.q.close) →
    (byteView t.mem).read64 c.a.now = c.a.q.close.now →
    ConnTeardown.X86_64.Entry rights (c.inner c.a.q.close) t ∧
    ∀ x, (c.inner c.a.q.close).owned x → c.nested x ∨ c.a.writes x

structure TeardownRun (rights : Rights) (c : Call) (t : Cpu) (tr : ConnTeardown.X86_64.Report) (u : Cpu) : Prop where
  entry : ConnTeardown.X86_64.Entry rights (c.inner c.a.q.close) t
  site : TeardownSite c t
  ran : ConnTeardown.X86_64.Execution rights (c.inner c.a.q.close) t tr u
  bound : ConnTeardown.X86_64.Bounded (c.inner c.a.q.close) tr


end Libp2p.ConnClose.X86_64
