import Models.PeerDownX86_64Trace
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)


def choice (c : Call) :=
  if retained c.a.q then preserveEvents c
  else if c.a.q.departure.scoring = 0 then disabledEvents c else expiredEvents c

def CloseRun (rights : Rights) (c : Call) (t a b m z u : Cpu) :=
  Segment rights c.base t (unlinkEvents c) a ∧
  Segment rights c.base a (choice c) b ∧
  (if retained c.a.q then m = b ∧ Segment rights c.base b (retainEvents c) z
   else Segment rights c.base b (releaseJobEvents c) m ∧
     PeerRelease.X86_64.Run rights (c.base-61152) m z c.a.q.release) ∧
  Segment rights c.base z (restore c) u

def CloseEntry (rights : Rights) (c : Call) (m : Cpu) :=
  ¬retained c.a.q → PeerRelease.X86_64.Boundary rights (c.base-61152) m c.a.q.release ∧ (ptr m = c.work ∧ arg m = c.a.child.cell ∧ m.regs.rdx = c.a.peer ∧ m.regs.rsp = c.frame-8)

def CloseValue (c : Call) (t a b m u : Cpu) :=
  a.mem = detach poke c.a.peer t.mem ∧ b.mem = a.mem ∧
  (if retained c.a.q then m = b else m.mem = (poke (poke b.mem (c.frame) (word c.a.q.release.count)) (c.frame-8) (c.base+316))) ∧
  u.mem = reference poke (fun n r a q => PeerRelease.reference (fun (n : Mem) a v => n.writeSize .d a (v.setWidth 64)) poke r a q n) c.a.peer c.a.child.cell c.a.q m.mem ∧
  u.regs.rax = 0 ∧ u.mxcsr = t.mxcsr


end Libp2p.PeerDown.X86_64
