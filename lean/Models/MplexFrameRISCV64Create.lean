import Models.MplexFrameHistory
import Models.MplexFrameRISCV64Sites
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM




def Call.allocate (c : Call) (q : StreamNew.Request) : StreamNew.RISCV64.Call :=
  ⟨c.create,c.a.state,c.frame+64,c.frame+88,c.frame,c.createRet,q⟩

def createState (c : Call) (p : Mapping) (q : StreamNew.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ CreateSite c t ∧
    (view p t).read64 (c.frame+64) = StreamNew.conn q ∧
    (view p t).read64 (c.frame+72) = q.wire ∧
    (view p t).read64 (c.frame+80) = q.flags ∧
    project c.a (view p (StreamNew.RISCV64.result (c.allocate q) p t)) = after

def Call.createArea (c : Call) (x : Word) :=
  c.nested x ∨ covers c.a.state c.a.extent x ∨ covers (c.frame+88) 8 x

def CreateEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ t : Machine, Stable p s t → Same c p s t → CreateSite c t →
    preparedState c.a (view p s) (project c.a (view p t)) →
    (view p t).read64 (c.frame+64) = StreamNew.conn c.a.q.stream →
    (view p t).read64 (c.frame+72) = c.a.q.stream.wire →
    (view p t).read64 (c.frame+80) = c.a.q.stream.flags →
    StreamNew.RISCV64.Boundary (c.allocate c.a.q.stream) p t ∧ (∀ x, (c.allocate c.a.q.stream).owned x → c.createArea x)

structure CreateRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : StreamNew.RISCV64.Boundary (c.allocate c.a.q.stream) p t
  site : CreateSite c t
  ran : StreamNew.RISCV64.Run (c.allocate c.a.q.stream) p t u
  bound : StreamNew.RISCV64.cost (c.allocate c.a.q.stream) ≤ 1350 + 11*c.a.q.stream.table.heads.length

end Libp2p.MplexFrame.RISCV64
