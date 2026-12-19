import Models.PeerDownRISCV64Trace
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)


def choice (c : Call) :=
  if retained c.a.q then preserveEvents c
  else if c.a.q.departure.scoring = 0 then disabledEvents c else expiredEvents c

def CloseRun (_p : Mapping) (c : Call) (t a b m z u : Machine) :=
  Segment c.base c.caller t (unlinkEvents c) a ∧
  Segment c.base c.caller a (choice c) b ∧
  (if retained c.a.q then m = b ∧ Segment c.base c.caller b (retainEvents c) z
   else Segment c.base c.caller b (releaseJobEvents c) m ∧
     PeerRelease.RISCV64.Run m z (c.base-57904) c.work c.a.child.cell c.a.peer (c.base+284) c.a.q.release) ∧
  Segment c.base c.caller z (restore c) u

def CloseEntry (p : Mapping) (c : Call) (m : Machine) :=
  ¬retained c.a.q → PeerRelease.RISCV64.Boundary p m (c.base-57904) c.work c.a.child.cell c.a.peer (c.base+284) c.a.q.release ∧ (m.regs.get? .x10 = some c.work ∧ m.regs.get? .x11 = some c.a.child.cell ∧ m.regs.get? .x12 = some c.a.peer)

def CloseValue (p : Mapping) (c : Call) (t a b m u : Machine) :=
  a.mem = (detach (storeWord p) c.a.peer t).mem ∧ b.mem = a.mem ∧
  (if retained c.a.q then m = b else m.mem = (storeWord p b (c.frame) (word c.a.q.release.count)).mem) ∧
  u.mem = (reference (storeWord p) (fun n r a q => PeerRelease.reference (PeerRelease.RISCV64.setState p) (storeWord p) r a q n) c.a.peer c.a.child.cell c.a.q m).mem ∧
  u.regs.get? .x10 = some 0 ∧ controls u = controls t


end Libp2p.PeerDown.RISCV64
