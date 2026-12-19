import Models.ConnTeardownHistory
import Models.ConnTeardownARM64Sites

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def marked (c : Call) (before : States c.a) :=
  writeState c.a before (c.a.connection+8) (c.a.q.flags ||| 256)

def reservedState (a : Args) (q : ActionReserve.Request) (before : States a) :=
  ActionReserve.appendRecord (writeState a) a.actions q before

structure Header (a : Args) (read : Word → Word) : Prop where
  extent : read a.actions = word a.q.capacity
  start : read (a.actions+8) = word a.q.offset
  used : read (a.actions+16) = word a.q.used

structure ActionEnvironment (c : Call) (s : State) (before : States c.a) : Prop where
  header : ∀ m, marked c before (project c.a m) → Header c.a m.read64
  entry : ∀ t : State, Same c s t.mem → t.status = .Running → ReserveSite c t →
    marked c before (project c.a t.mem) → ShellEvent.Valid (reservation c.a.q) →
    Header c.a t.mem.read64 → t.mem.read64 (c.frame+64) = 32 →
    t.mem.read64 (c.frame+72) = 9 → ShellEvent.ARM64.CallBoundary c.reserve t (reservation c.a.q)
  accepted : ShellEvent.Fits (reservation c.a.q) → ∀ m,
    reservedState c.a (reservation c.a.q) (marked c before) (project c.a m) →
    m.read64 (c.a.actions+8) = word c.a.q.offset ∧
    m.read64 (c.a.actions+16) = word (c.a.q.used+32) ∧ m.read64 (c.a.connection+24) = c.a.q.tag

structure ActionRun (c : Call) (t u : State) : Prop where
  entry : ShellEvent.ARM64.CallBoundary c.reserve t (reservation c.a.q)
  site : ReserveSite c t
  ran : ActionReserve.ARM64.Run c.reserve t u (reservation c.a.q)
  bound : (ShellEvent.ARM64.events c.reserve t (reservation c.a.q)).length ≤ 29

end Libp2p.ConnTeardown.ARM64
