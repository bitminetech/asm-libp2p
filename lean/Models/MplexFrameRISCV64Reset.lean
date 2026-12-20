import Models.MplexFrameHistory
import Models.MplexFrameRISCV64Sites
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM




def Call.enqueue (c : Call) (count value : Word) : MuxRst.RISCV64.Call :=
  ⟨c.reset,c.a.connection+1632,c.frame+64,c.resetRet,count,value.setWidth 32⟩

def resetState (c : Call) (p : Mapping) (count value : Word) (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ ResetSite c t ∧
    (view p t).read64 (c.frame+64) = value ∧
    (view p t).read64 (c.a.connection+1632) = count ∧
    project c.a (view p (MuxRst.RISCV64.resultState (c.enqueue count value) p t)) = after

def ResetEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) :=
  ∀ t : Machine, Stable p s t → Same c p s t → ResetSite c t →
    before (project c.a (view p t)) →
    (view p t).read64 (c.frame+64) = c.a.q.header+5 →
    MuxRst.RISCV64.Entry (c.enqueue c.a.q.resets (c.a.q.header+5)) p t ∧
    (view p t).read64 (c.a.connection+1632) = c.a.q.resets

structure ResetRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : MuxRst.RISCV64.Entry (c.enqueue c.a.q.resets (c.a.q.header+5)) p t
  site : ResetSite c t
  input : (view p t).read64 (c.frame+64) = c.a.q.header+5
  ran : MuxRst.RISCV64.Run (c.enqueue c.a.q.resets (c.a.q.header+5)) t u

end Libp2p.MplexFrame.RISCV64
