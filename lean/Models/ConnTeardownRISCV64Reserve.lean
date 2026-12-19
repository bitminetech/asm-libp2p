import Models.ConnTeardownHistory
import Models.ConnTeardownRISCV64Sites
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def marked (c : Call) (before : States c.a) :=
  writeState c.a before (c.a.connection+8) (c.a.q.flags ||| 256)

def reservedState (a : Args) (q : ActionReserve.Request) (before : States a) :=
  ActionReserve.appendRecord (writeState a) a.actions q before

structure Header (a : Args) (read : Word → Word) : Prop where
  extent : read a.actions = word a.q.capacity
  start : read (a.actions+8) = word a.q.offset
  used : read (a.actions+16) = word a.q.used

structure ActionEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) : Prop where
  header : ∀ m, marked c before (project c.a m) → Header c.a m.read64
  entry : ∀ t : Machine, Stable p s t → Same c p s t → ReserveSite c t →
    marked c before (project c.a (view p t)) → ShellEvent.Valid (reservation c.a.q) →
    Header c.a (view p t).read64 → (view p t).read64 (c.frame+64) = 32 →
    (view p t).read64 (c.frame+72) = 9 → ShellEvent.RISCV64.Boundary p t c.reserve c.a.actions (c.frame+64) c.reserveRet (reservation c.a.q)
  accepted : ShellEvent.Fits (reservation c.a.q) → ∀ m,
    reservedState c.a (reservation c.a.q) (marked c before) (project c.a m) →
    m.read64 (c.a.actions+8) = word c.a.q.offset ∧
    m.read64 (c.a.actions+16) = word (c.a.q.used+32) ∧ m.read64 (c.a.connection+24) = c.a.q.tag

structure ActionRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : ShellEvent.RISCV64.Boundary p t c.reserve c.a.actions (c.frame+64) c.reserveRet (reservation c.a.q)
  site : ReserveSite c t
  ran : ActionReserve.RISCV64.Run t u c.reserve c.a.actions (c.frame+64) c.reserveRet (reservation c.a.q)
  bound : (ShellEvent.RISCV64.publicTrace c.reserve c.a.actions (c.frame+64) (reservation c.a.q)).length ≤ 27

end Libp2p.ConnTeardown.RISCV64
