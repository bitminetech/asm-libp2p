import Models.ConnCloseHistory
import Models.ConnCloseRISCV64Sites
import Models.ConnCloseRISCV64Handle
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Call.notify (c : Call) (q : ConnSendClose.Request) : ConnSendClose.RISCV64.Call :=
  ⟨c.send,c.a.connection,c.a.actions,c.frame+48,c.frame,c.sendRet,q⟩

def sendState (c : Call) (p : Mapping) (q : ConnSendClose.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ SendSite c t ∧
    ConnSendClose.Inputs (view p t).read64 c.a.connection c.a.actions (c.frame+48) q ∧
    project c.a (view p (ConnSendClose.RISCV64.result (c.notify q) p t)) = after

structure SendEnvironment (c : Call) (p : Mapping) (s : Machine) : Prop where
  fields : ∀ m, marked c p s (project c.a m) →
    m.read64 (c.a.connection+8) = c.a.q.send.flags ∧
    m.read64 c.a.actions = word c.a.q.send.extent ∧
    m.read64 (c.a.actions+8) = word c.a.q.send.offset ∧
    m.read64 (c.a.actions+16) = word c.a.q.send.count
  entry : ∀ t : Machine, Stable p s t → Same c p s t → SendSite c t → marked c p s (project c.a (view p t)) →
    ConnSendClose.Valid c.a.q.send →
    ConnSendClose.Inputs (view p t).read64 c.a.connection c.a.actions (c.frame+48) c.a.q.send →
    ConnSendClose.RISCV64.Boundary (c.notify c.a.q.send) p t ∧ ∀ x, (c.notify c.a.q.send).owned x → c.nested x ∨ c.a.writes x

structure SendRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : ConnSendClose.RISCV64.Boundary (c.notify c.a.q.send) p t
  site : SendSite c t
  ran : ConnSendClose.RISCV64.Run (c.notify c.a.q.send) t u
  bound : (ConnSendClose.RISCV64.events (c.notify c.a.q.send)).length ≤ 24


end Libp2p.ConnClose.RISCV64
