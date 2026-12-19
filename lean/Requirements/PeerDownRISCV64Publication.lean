import Requirements.PeerDownRISCV64Closing
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)


def PublishRun (p : Mapping) (c : Call) (t m r a v w u : Machine) :=
  Segment c.base c.caller t (prepareActionEvents c) m ∧
  ActionReserve.RISCV64.Run m r (c.base-79920) c.a.actions c.work (c.base+64) c.a.q.action ∧
  if ShellEvent.Fits c.a.q.action then
    Segment c.base c.caller r (acceptedEvents c) a ∧
    Segment c.base c.caller a (publishEvents c) v ∧
    Segment c.base c.caller v (copyJobEvents c) w ∧
    Copy.RISCV64.Serial (c.base-81344) c.work c.a.source c.a.target (c.base+164) p w u
  else Segment c.base c.caller r (skippedEvents c) u ∧ a = u ∧ v = u ∧ w = u

def PublishEntry (p : Mapping) (c : Call) (m w : Machine) :=
  ShellEvent.RISCV64.Boundary p m (c.base-79920) c.a.actions c.work (c.base+64) c.a.q.action ∧
  (m.regs.get? .x10 = some c.a.actions ∧ m.regs.get? .x11 = some c.work) ∧
  (ShellEvent.Fits c.a.q.action → Copy.RISCV64.Entry p (c.base-81344) c.work c.a.source c.a.target (c.base+164) c.buffers w ∧
    (w.regs.get? .x10 = some c.work ∧ w.regs.get? .x11 = some c.a.source ∧ w.regs.get? .x12 = some c.a.target))

def PublishValue (p : Mapping) (c : Call) (t m r a v w u : Machine) :=
  m.mem = (storeWord p (storeWord p t (c.frame) (80)) (c.frame+8) (8)).mem ∧
  r.regs.get? .x10 = some (ShellEvent.status c.a.q.action) ∧
  r.mem = (reserved c p m).mem ∧
  controls u = controls t ∧
  if ShellEvent.Fits c.a.q.action then
    disconnected c.a.q = some (handle c.a.q,c.a.q.id) ∧
    loadWord p r (c.a.actions+16) = word (ShellEvent.newCount c.a.q.action) ∧
    a.mem = r.mem ∧
    v.mem = (storeWord p (storeWord p a (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)).mem ∧
    w.mem = (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p v (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length)).mem ∧
    Descriptor c.a (loadWord p w) c.work ∧
      Copy.RISCV64.readCopyJob p w c.work = jobWords c.a ∧
      Copy.RISCV64.Status u 0 ∧
      CopyView c.a (p.view w).byteAt (p.view u).byteAt ∧ Delivered c.a ((p.view u).byteAt)
  else disconnected c.a.q = none ∧ u.mem = r.mem


end Libp2p.PeerDown.RISCV64
