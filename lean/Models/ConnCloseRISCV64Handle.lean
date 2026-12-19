import Models.ConnCloseHistory
import Models.ConnCloseRISCV64Sites
import Models.ConnCloseRISCV64Nested
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Call.lookup (c : Call) : ConnHandle.RISCV64.Call :=
  ⟨c.makeHandle,c.a.state,c.a.input+8,c.frame+48,c.frame,c.makeHandleRet,c.a.extent,c.a.q.pick⟩

def drained (c : Call) (p : Mapping) (s : Machine) :=
  closeState c p c.a.q.close (initial c.a (view p s))

def marked (c : Call) (p : Mapping) (s : Machine) :=
  writeState c.a (drained c p s) c.a.connection (closingWord c.a.q.header)

def HandleEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ t : Machine, Stable p s t → Same c p s t → MakehandleSite c t →
    marked c p s (project c.a (view p t)) →
    ConnHandle.RISCV64.Entry c.lookup p t ∧ ∀ x, c.lookup.frame.Contains x → c.nested x

structure HandleRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : ConnHandle.RISCV64.Entry c.lookup p t
  site : MakehandleSite c t
  ran : ConnHandle.RISCV64.Run c.lookup t u


end Libp2p.ConnClose.RISCV64
