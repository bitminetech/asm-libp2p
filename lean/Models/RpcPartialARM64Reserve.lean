import Models.RpcPartialARM64Sites

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


structure Header (a : Args) (read : Word → Word) : Prop where
  extent : read a.actions = word a.q.capacity
  start : read (a.actions+8) = word a.q.first
  used : read (a.actions+16) = word a.q.count

def ActionEnvironment (c : Call) (s : State) :=
  ∀ (f : Fields) (t : State), Same c s t.mem → t.status = .Running → ReserveSite c t →
    ShellEvent.Valid (action c.a.q f) →
    Header c.a t.mem.read64 → t.mem.read64 (c.frame+472) = word (action c.a.q f).length →
    t.mem.read64 (c.frame+480) = 20 → ShellEvent.ARM64.CallBoundary c.reserve t (action c.a.q f)

structure ActionRun (c : Call) (f : Fields) (t u : State) : Prop where
  entry : ShellEvent.ARM64.CallBoundary c.reserve t (action c.a.q f)
  site : ReserveSite c t
  ran : ActionReserve.ARM64.Run c.reserve t u (action c.a.q f)
  bound : (ShellEvent.ARM64.events c.reserve t (action c.a.q f)).length ≤ 5 * (action c.a.q f).words + 19

end Libp2p.RpcPartial.ARM64
