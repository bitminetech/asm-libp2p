import Models.RpcPartialRISCV64Sites
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


structure Header (a : Args) (read : Word → Word) : Prop where
  extent : read a.actions = word a.q.capacity
  start : read (a.actions+8) = word a.q.first
  used : read (a.actions+16) = word a.q.count

def ActionEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ (f : Fields) (t : Machine), Stable p s t → Same c p s t → ReserveSite c t →
    ShellEvent.Valid (action c.a.q f) →
    Header c.a (view p t).read64 → (view p t).read64 (c.frame+472) = word (action c.a.q f).length →
    (view p t).read64 (c.frame+480) = 20 → ShellEvent.RISCV64.Boundary p t c.reserve c.a.actions (c.frame+472) c.reserveRet (action c.a.q f)

structure ActionRun (c : Call) (p : Mapping) (f : Fields) (t u : Machine) : Prop where
  entry : ShellEvent.RISCV64.Boundary p t c.reserve c.a.actions (c.frame+472) c.reserveRet (action c.a.q f)
  site : ReserveSite c t
  ran : ActionReserve.RISCV64.Run t u c.reserve c.a.actions (c.frame+472) c.reserveRet (action c.a.q f)
  bound : (ShellEvent.RISCV64.publicTrace c.reserve c.a.actions (c.frame+472) (action c.a.q f)).length ≤ 5 * (action c.a.q f).words + 17

end Libp2p.RpcPartial.RISCV64
