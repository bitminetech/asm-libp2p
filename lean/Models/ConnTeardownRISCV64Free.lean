import Models.ConnTeardownHistory
import Models.ConnTeardownRISCV64Sites
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def Call.rx (c : Call) (q : HeapFree.Request) : HeapFree.RISCV64.Call :=
  ⟨c.release,c.a.state,c.frame+64,c.frame,c.releaseRet,q⟩

def freeState (c : Call) (p : Mapping) (q : HeapFree.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ ReleaseSite c t ∧
    HeapFree.Inputs (view p t).read64 c.a.state (c.frame+64) q ∧
    project c.a (view p (HeapFree.RISCV64.result (c.rx q) p t)) = after

structure FreeEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) : Prop where
  fields : ∀ m, before (project c.a m) → m.read64 (c.a.connection+128) = c.a.q.rx.offset ∧
    HeapFree.Holds m.read64 c.a.state (HeapFree.inputFields c.a.q.rx)
  entry : ∀ t : Machine, Stable p s t → Same c p s t → ReleaseSite c t → before (project c.a (view p t)) →
    HeapFree.Valid c.a.q.rx → HeapFree.Inputs (view p t).read64 c.a.state (c.frame+64) c.a.q.rx →
    HeapFree.RISCV64.Boundary (c.rx c.a.q.rx) p t ∧
    ∀ x, (c.rx c.a.q.rx).owned x → c.nested x ∨ c.a.writes x

structure FreeRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : HeapFree.RISCV64.Boundary (c.rx c.a.q.rx) p t
  site : ReleaseSite c t
  ran : HeapFree.RISCV64.Run (c.rx c.a.q.rx) t u
  bound : (HeapFree.RISCV64.events (c.rx c.a.q.rx)).length ≤ 930

def preFree (c : Call) := releaseAddressEvents c ++ releaseArgsEvents c ++ releaseCallEvents c
def postFree (c : Call) := restoreAddressEvents c ++ clearParserEvents c

def ClearRun (c : Call) (p : Mapping) (t u : Machine) (tr : Machine × Machine) :=
  Segment c.base c.caller t (preFree c) tr.1 ∧ FreeRun c p tr.1 tr.2 ∧
    Segment c.base c.caller tr.2 (postFree c) u

end Libp2p.ConnTeardown.RISCV64
