import Models.ConnTeardownHistory
import Models.ConnTeardownStreamData
import Models.ConnTeardownX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def killState (c : Call) (r : StreamKill.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ KillSite c t ∧
    StreamKill.Inputs (byteView t.mem).read64 c.a.state (c.frame+64) c.a.actions r ∧
    project c.a (byteView (StreamKill.X86_64.result c.kill t r)) = after

def prior (c : Call) (s : Cpu) (done : List StreamKill.Request) :=
  drain (killState c ) done (initial c.a (byteView s.mem))

def drained (c : Call) (s : Cpu) := prior c s c.a.q.streams

structure StreamEnvironment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  fields : ∀ done r tail, c.a.q.streams = done ++ r :: tail → ∀ m,
    prior c s done (project c.a m) → StreamData c.a r m.read64 ∧ StreamRest c.a r m.read64
  empty : ∀ m, drained c s (project c.a m) → m.read64 (c.a.connection+1520) = -1
  entry : ∀ done r tail, c.a.q.streams = done ++ r :: tail → ∀ t : Cpu,
    Same c s t.mem → t.ms = none → KillSite c t → prior c s done (project c.a (byteView t.mem)) →
    StreamKill.Valid r → StreamKill.Inputs (byteView t.mem).read64 c.a.state (c.frame+64) c.a.actions r →
    StreamKill.X86_64.Boundary rights c.kill t r ∧
    ∀ x, StreamKill.X86_64.owned t r x → c.nested x ∨ c.a.writes x

structure KillRun (rights : Rights) (c : Call) (r : StreamKill.Request) (t u : Cpu) : Prop where
  entry : StreamKill.X86_64.Boundary rights c.kill t r
  site : KillSite c t
  ran : StreamKill.X86_64.Run rights c.kill t u r
  bound : ∃ records, StreamKill.X86_64.Traced rights c.kill t u r records ∧
    (StreamKill.X86_64.entry c.kill t r).length + (records.map StreamFree.X86_64.Record.cost).sum +
      (StreamKill.X86_64.exitPath c.kill t).length ≤ 2050 + 942*r.reset.nodes.length

def StreamsRun (rights : Rights) (c : Call) :
    List StreamKill.Request → Cpu → Cpu → List (Cpu × Cpu) → Prop
  | [], t, u, tr => Segment rights c.base t (readHeadEvents c ++ emptyEvents c) u ∧ tr = []
  | r::rs, t, u, tr =>
    ∃ a b d tail, Segment rights c.base t (prepareEvents c r ++ killCallEvents c) a ∧
      KillRun rights c r a b ∧ Segment rights c.base b (againEvents c) d ∧
      StreamsRun rights c rs d u tail ∧ tr = (a,b)::tail

end Libp2p.ConnTeardown.X86_64
