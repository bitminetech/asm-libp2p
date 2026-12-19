import Models.ConnTeardownX86_64Reserve
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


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

def DialRun (rights : Rights) (c : Call) (t u : Cpu) (tr : Option (Cpu × Cpu)) :=
  if report c.a.q.flags then
    ∃ a b, Segment rights c.base t (flagEvents c ++ notifyEvents c) a ∧
      ActionRun rights c a b ∧ Segment rights c.base b (deliveryEvents c) u ∧ tr = some (a,b)
  else Segment rights c.base t (flagEvents c) u ∧ tr = none

end Libp2p.ConnTeardown.X86_64
