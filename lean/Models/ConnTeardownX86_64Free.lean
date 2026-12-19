import Models.ConnTeardownHistory
import Models.ConnTeardownX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def freeState (c : Call) (q : HeapFree.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ ReleaseSite c t ∧
    HeapFree.Inputs (byteView t.mem).read64 c.a.state (c.frame+64) q ∧
    project c.a (byteView (HeapFree.X86_64.result t q)) = after

structure FreeEnvironment (rights : Rights) (c : Call) (s : Cpu) (before : States c.a) : Prop where
  fields : ∀ m, before (project c.a m) → m.read64 (c.a.connection+128) = c.a.q.rx.offset ∧
    HeapFree.Holds m.read64 c.a.state (HeapFree.inputFields c.a.q.rx)
  entry : ∀ t : Cpu, Same c s t.mem → t.ms = none → ReleaseSite c t → before (project c.a (byteView t.mem)) →
    HeapFree.Valid c.a.q.rx → HeapFree.Inputs (byteView t.mem).read64 c.a.state (c.frame+64) c.a.q.rx →
    HeapFree.X86_64.Boundary rights c.release t c.a.q.rx ∧
    ∀ x, HeapFree.X86_64.owned t c.a.q.rx x → c.nested x ∨ c.a.writes x

structure FreeRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : HeapFree.X86_64.Boundary rights c.release t c.a.q.rx
  site : ReleaseSite c t
  ran : HeapFree.X86_64.Run rights c.release t u c.a.q.rx
  bound : (HeapFree.X86_64.events c.release t c.a.q.rx).length ≤ 930

def preFree (c : Call) := releaseAddressEvents c ++ releaseArgsEvents c ++ releaseCallEvents c
def postFree (c : Call) := restoreAddressEvents c ++ clearParserEvents c

def ClearRun (rights : Rights) (c : Call) (t u : Cpu) (tr : Cpu × Cpu) :=
  Segment rights c.base t (preFree c) tr.1 ∧ FreeRun rights c tr.1 tr.2 ∧
    Segment rights c.base tr.2 (postFree c) u

end Libp2p.ConnTeardown.X86_64
