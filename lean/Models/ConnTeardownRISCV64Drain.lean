import Models.ConnTeardownHistory
import Models.ConnTeardownStreamData
import Models.ConnTeardownRISCV64Sites
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def Call.victim (c : Call) (r : StreamKill.Request) : StreamKill.RISCV64.Call :=
  ⟨c.kill,c.a.state,c.frame+64,c.a.actions,c.frame,c.killRet,r⟩

def killState (c : Call) (p : Mapping) (r : StreamKill.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ KillSite c t ∧
    StreamKill.Inputs (view p t).read64 c.a.state (c.frame+64) c.a.actions r ∧
    project c.a (view p (StreamKill.RISCV64.result (c.victim r) p t)) = after

def prior (c : Call) (p : Mapping) (s : Machine) (done : List StreamKill.Request) :=
  drain (killState c p ) done (initial c.a (view p s))

def drained (c : Call) (p : Mapping) (s : Machine) := prior c p s c.a.q.streams

structure StreamEnvironment (c : Call) (p : Mapping) (s : Machine) : Prop where
  fields : ∀ done r tail, c.a.q.streams = done ++ r :: tail → ∀ m,
    prior c p s done (project c.a m) → StreamData c.a r m.read64 ∧ StreamRest c.a r m.read64
  empty : ∀ m, drained c p s (project c.a m) → m.read64 (c.a.connection+1520) = -1
  entry : ∀ done r tail, c.a.q.streams = done ++ r :: tail → ∀ t : Machine,
    Stable p s t → Same c p s t → KillSite c t → prior c p s done (project c.a (view p t)) →
    StreamKill.Valid r → StreamKill.Inputs (view p t).read64 c.a.state (c.frame+64) c.a.actions r →
    StreamKill.RISCV64.Boundary (c.victim r) p t ∧
    ∀ x, (c.victim r).owned x → c.nested x ∨ c.a.writes x

structure KillRun (c : Call) (p : Mapping) (r : StreamKill.Request) (t u : Machine) : Prop where
  entry : StreamKill.RISCV64.Boundary (c.victim r) p t
  site : KillSite c t
  ran : StreamKill.RISCV64.Run (c.victim r) p t u
  bound : StreamKill.RISCV64.cost (c.victim r) ≤ 2050 + 942*r.reset.nodes.length

def StreamsRun (c : Call) (p : Mapping) :
    List StreamKill.Request → Machine → Machine → List (Machine × Machine) → Prop
  | [], t, u, tr => Segment c.base c.caller t (readHeadEvents c ++ emptyEvents c) u ∧ tr = []
  | r::rs, t, u, tr =>
    ∃ a b d tail, Segment c.base c.caller t (prepareEvents c r ++ killCallEvents c) a ∧
      KillRun c p r a b ∧ Segment c.base c.caller b (againEvents c) d ∧
      StreamsRun c p rs d u tail ∧ tr = (a,b)::tail

end Libp2p.ConnTeardown.RISCV64
