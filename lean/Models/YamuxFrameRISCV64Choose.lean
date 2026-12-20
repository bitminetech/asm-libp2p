import Models.YamuxFrameHistory
import Models.YamuxFrameRISCV64Sites
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM




def Call.delegate (c : Call) (q : YamuxStream.Request) : YamuxStream.RISCV64.Call :=
  ⟨c.choose,c.a.state,c.frame+64,c.frame+88,c.frame,c.chooseRet,q⟩

def chooseState (c : Call) (p : Mapping) (q : YamuxStream.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ ChooseSite c t ∧
    (view p t).read64 (c.frame+64) = YamuxStream.conn q ∧
    (view p t).read64 (c.frame+72) = q.stream.wire ∧
    (view p t).read64 (c.frame+80) = q.side ∧
    project c.a ((view p) (YamuxStream.reference (storeWord p) (YamuxStream.RISCV64.storeShort p) c.a.state (c.frame+88) q t)) = after

def Call.chooseArea (c : Call) (x : Word) :=
  c.nested x ∨ covers c.a.state c.a.extent x ∨ covers (c.frame+88) 8 x

def ChooseEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ t : Machine, Stable p s t → Same c p s t → ChooseSite c t →
    initial c.a (view p s) (project c.a (view p t)) →
    (view p t).read64 (c.frame+64) = YamuxStream.conn c.a.q.stream →
    (view p t).read64 (c.frame+72) = c.a.q.stream.stream.wire →
    (view p t).read64 (c.frame+80) = c.a.q.stream.side →
    YamuxStream.RISCV64.Boundary (c.delegate c.a.q.stream) p t ∧ (∀ x, (c.delegate c.a.q.stream).owned x → c.chooseArea x) ∧
    (∀ x, (c.delegate c.a.q.stream).scratch x → c.nested x)

structure ChooseRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : YamuxStream.RISCV64.Boundary (c.delegate c.a.q.stream) p t
  site : ChooseSite c t
  ran : YamuxStream.RISCV64.Run (c.delegate c.a.q.stream) p t u
  bound : YamuxStream.RISCV64.cost (c.delegate c.a.q.stream) ≤ 1450 + 26*c.a.q.stream.chain.length + 11*c.a.q.stream.stream.table.heads.length

end Libp2p.YamuxFrame.RISCV64
