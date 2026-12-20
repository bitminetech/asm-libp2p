import Models.MplexFramePacket
import Models.MplexFrameRISCV64Sites
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM




def Call.endChild (c : Call) (q : MuxEndFrame.Request) : MuxEndFrame.RISCV64.Call :=
  ⟨c.finishFrame,c.a.state,c.frame+64,c.a.actions,c.frame,c.finishFrameRet,q⟩

def finishState (c : Call) (p : Mapping) (q : MuxEndFrame.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ FinishFrameSite c t ∧
    EndPacket q c.frame (view p t) ∧ project c.a (view p (MuxEndFrame.RISCV64.result (c.endChild q) p t)) = after

def FinishEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) :=
  ∀ t : Machine, Stable p s t → Same c p s t → FinishFrameSite c t →
    before (project c.a (view p t)) →
    EndPacket c.a.q.finish c.frame (view p t) →
    MuxEndFrame.RISCV64.Boundary (c.endChild c.a.q.finish) p t ∧ (∀ x, (c.endChild c.a.q.finish).owned x → c.nested x ∨ c.a.writes x)

structure FinishRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : MuxEndFrame.RISCV64.Boundary (c.endChild c.a.q.finish) p t
  site : FinishFrameSite c t
  input : EndPacket c.a.q.finish c.frame (view p t)
  ran : MuxEndFrame.RISCV64.Run (c.endChild c.a.q.finish) p t u
  bound : MuxEndFrame.RISCV64.cost (c.endChild c.a.q.finish) ≤ 2100 + 942*c.a.q.finish.kill.reset.nodes.length

end Libp2p.MplexFrame.RISCV64
