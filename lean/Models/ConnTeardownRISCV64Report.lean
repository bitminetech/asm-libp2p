import Models.ConnTeardownRISCV64Reserve
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def dialOutcome (c : Call) (before : States c.a) :=
  if report c.a.q.flags then
    let appended := reservedState c.a (reservation c.a.q) (marked c before)
    if ShellEvent.Fits (reservation c.a.q) then
      fill (writeState c.a) c.a.actions (reservation c.a.q) c.a.q.tag c.a.q.reason appended
    else appended
  else before

def flagEvents (c : Call) :=
  if c.a.q.flags &&& 1 = 0 then readFlagsEvents c ++ inboundEvents c
  else readFlagsEvents c ++ inboundEvents c ++ reportedEvents c ++ alreadyEvents c

def notifyEvents (c : Call) :=
  markEvents c ++ sizeArgEvents c ++ reserveArgsEvents c ++ reserveCallEvents c

def deliveryEvents (c : Call) :=
  if ShellEvent.Fits (reservation c.a.q) then
    fullEvents c ++ actionCursorEvents c ++ actionBodyEvents c ++ timeTagEvents c ++
      reasonArgEvents c ++ reasonValueEvents c
  else fullEvents c

def DialRun (c : Call) (p : Mapping) (t u : Machine) (tr : Option (Machine × Machine)) :=
  if report c.a.q.flags then
    ∃ a b, Segment c.base c.caller t (flagEvents c ++ notifyEvents c) a ∧
      ActionRun c p a b ∧ Segment c.base c.caller b (deliveryEvents c) u ∧ tr = some (a,b)
  else Segment c.base c.caller t (flagEvents c) u ∧ tr = none

end Libp2p.ConnTeardown.RISCV64
