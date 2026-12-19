import Requirements.PeerDownX86_64Closing
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)


def PublishRun (rights : Rights) (c : Call) (t m r a v w u : Cpu) :=
  Segment rights c.base t (prepareActionEvents c) m ∧
  ActionReserve.X86_64.Run (actionRights rights) (c.base-92816) m r c.a.q.action ∧
  if ShellEvent.Fits c.a.q.action then
    Segment rights c.base r (acceptedEvents c) a ∧
    Segment rights c.base a (publishEvents c) v ∧
    Segment rights c.base v (copyJobEvents c) w ∧
    Copy.X86_64.Serial (c.base-94480) w u
  else Segment rights c.base r (skippedEvents c) u ∧ a = u ∧ v = u ∧ w = u

def PublishEntry (rights : Rights) (c : Call) (m w : Cpu) :=
  ShellEvent.X86_64.Boundary (actionRights rights) (c.base-92816) m c.a.q.action ∧
  (ptr m = c.a.actions ∧ arg m = c.work ∧ m.regs.rsp = c.frame-8) ∧
  (ShellEvent.Fits c.a.q.action → Copy.X86_64.Entry (c.base-94480) w 48 48 ∧
    (ptr w = c.work ∧ arg w = c.a.source ∧ w.regs.rdx = c.a.target ∧ w.regs.rsp = c.frame-8))

def PublishValue (c : Call) (t m r a v w u : Cpu) :=
  m.mem = (poke (poke (poke t.mem (c.frame) (80)) (c.frame+8) (8)) (c.frame-8) (c.base+66)) ∧
  r.regs.rax = ShellEvent.status c.a.q.action ∧
  r.mem = reserved c m ∧
  u.mxcsr = t.mxcsr ∧
  if ShellEvent.Fits c.a.q.action then
    disconnected c.a.q = some (handle c.a.q,c.a.q.id) ∧
    peek r.mem (c.a.actions+16) = word (ShellEvent.newCount c.a.q.action) ∧
    a.mem = r.mem ∧
    v.mem = (poke (poke a.mem (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)) ∧
    w.mem = (poke (poke (poke (poke (poke (poke (poke v.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length)) (c.frame-8) (c.base+181)) ∧
    Descriptor c.a (peek w.mem) c.work ∧
      Copy.X86_64.readJob w = jobWords c.a ∧
      u.regs.rax = 0 ∧
      CopyView c.a w.mem.read u.mem.read ∧ Delivered c.a (u.mem.read)
  else disconnected c.a.q = none ∧ u.mem = r.mem


end Libp2p.PeerDown.X86_64
