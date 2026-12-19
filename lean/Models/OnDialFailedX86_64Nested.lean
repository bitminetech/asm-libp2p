import Models.OnDialFailedHistory
import Models.OnDialFailedX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.OnDialFailed.X86_64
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
    (byteView t.mem).read64 (c.frame+40) = c.a.q.close.reason →
    (byteView t.mem).read64 (c.frame+48) = word (ConnTeardown.conn c.a.q.close) →
    (byteView t.mem).read64 c.a.now = c.a.q.close.now →
    ConnTeardown.X86_64.Entry rights (c.inner c.a.q.close) t ∧
    ∀ x, (c.inner c.a.q.close).owned x → c.nested x ∨ c.a.writes x

structure TeardownRun (rights : Rights) (c : Call) (t : Cpu) (tr : ConnTeardown.X86_64.Report) (u : Cpu) : Prop where
  entry : ConnTeardown.X86_64.Entry rights (c.inner c.a.q.close) t
  site : TeardownSite c t
  ran : ConnTeardown.X86_64.Execution rights (c.inner c.a.q.close) t tr u
  bound : ConnTeardown.X86_64.Bounded (c.inner c.a.q.close) tr

def releaseState (c : Call) (q : ConnFree.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ ReleaseSite c t ∧
    ConnFree.Inputs (byteView t.mem).read64 c.a.state (c.frame+48) q ∧
    project c.a (byteView (ConnFree.X86_64.result c.release t q)) = after

def ready (c : Call) (s : Cpu) :=
  if phase c.a.q = 7 then initial c.a (byteView s.mem)
  else closeState c c.a.q.close (initial c.a (byteView s.mem))

structure ReleaseEnvironment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  fields : ∀ m, ready c s (project c.a m) →
    m.read64 (ConnFree.record c.a.state c.a.q.free+128) = c.a.q.free.heap.offset ∧
    m.read64 (c.a.state+1584) = word c.a.q.free.live ∧
    HeapFree.Holds m.read64 c.a.state (HeapFree.inputFields c.a.q.free.heap)
  entry : ∀ t : Cpu, Same c s t.mem → t.ms = none → ReleaseSite c t → ready c s (project c.a (byteView t.mem)) →
    ConnFree.Valid c.a.q.free → ConnFree.Inputs (byteView t.mem).read64 c.a.state (c.frame+48) c.a.q.free →
    ConnFree.X86_64.Boundary rights c.release t c.a.q.free ∧
    ∀ x, ConnFree.X86_64.owned t c.a.q.free x → c.nested x ∨ c.a.writes x

structure ReleaseRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : ConnFree.X86_64.Boundary rights c.release t c.a.q.free
  site : ReleaseSite c t
  ran : ConnFree.X86_64.Run rights c.release t u c.a.q.free
  bound : (ConnFree.X86_64.events c.release t c.a.q.free).length ≤ 944


end Libp2p.OnDialFailed.X86_64
