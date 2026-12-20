import Models.RpcMsgRISCV64Sites
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Call.penalty (c : Call) (i : Nat) : ScoreInvalid.RISCV64.Call :=
  ⟨c.invalid,c.a.state,c.frame+96,c.frame,c.invalidRet,score c.a.q i⟩

def InvalidEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ (i : Nat), i < c.a.q.entries.length → ScoreInvalid.Valid (score c.a.q i) →
    ∀ t : Machine, Stable p s t → Same c p s t → InvalidSite c t →

    ScoreInvalid.Inputs (view p t).read64 c.a.state (c.frame+96) (score c.a.q i) → ScoreInvalid.RISCV64.Boundary (c.penalty i) p t

abbrev InvalidTrace := ScoreInvalid.RISCV64.Trace

structure InvalidRun (c : Call) (p : Mapping) (i : Nat) (t u : Machine) (es : InvalidTrace) : Prop where
  entry : ScoreInvalid.RISCV64.Boundary (c.penalty i) p t
  site : InvalidSite c t
  ran : ScoreInvalid.RISCV64.Run (c.penalty i) p t es u

end Libp2p.RpcMsg.RISCV64
