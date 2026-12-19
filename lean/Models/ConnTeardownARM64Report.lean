import Models.ConnTeardownARM64Reserve

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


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

def DialRun (c : Call) (t u : State) (tr : Option (State × State)) :=
  if report c.a.q.flags then
    ∃ a b, Segment c.base t (flagEvents c ++ notifyEvents c) a ∧
      ActionRun c a b ∧ Segment c.base b (deliveryEvents c) u ∧ tr = some (a,b)
  else Segment c.base t (flagEvents c) u ∧ tr = none

end Libp2p.ConnTeardown.ARM64
