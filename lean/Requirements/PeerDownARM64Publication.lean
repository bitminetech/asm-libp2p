import Requirements.PeerDownARM64Closing
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


def PublishRun (c : Call) (t m r a v w u : State) :=
  Segment c.base t (prepareActionEvents c) m ∧
  ActionReserve.ARM64.Run (c.base-88544) m r c.a.q.action ∧
  if ShellEvent.Fits c.a.q.action then
    Segment c.base r (acceptedEvents c) a ∧
    Segment c.base a (publishEvents c) v ∧
    Segment c.base v (copyJobEvents c) w ∧
    Copy.ARM64.Serial (c.base-90320) w u
  else Segment c.base r (skippedEvents c) u ∧ a = u ∧ v = u ∧ w = u

def PublishEntry (c : Call) (m w : State) :=
  ShellEvent.ARM64.CallBoundary (c.base-88544) m c.a.q.action ∧
  (ptr m = c.a.actions ∧ arg m = c.work) ∧
  (ShellEvent.Fits c.a.q.action → Copy.ARM64.Entry (c.base-90320) w 48 48 ∧
    (ptr w = c.work ∧ arg w = c.a.source ∧ w.readReg64 .x2 = c.a.target))

def PublishValue (c : Call) (t m r a v w u : State) :=
  m.mem = (poke (poke t.mem (c.frame+48) (80)) (c.frame+56) (8)) ∧
  ptr r = ShellEvent.status c.a.q.action ∧
  r.mem = reserved c m ∧
  u.fpsr = t.fpsr ∧
  if ShellEvent.Fits c.a.q.action then
    disconnected c.a.q = some (handle c.a.q,c.a.q.id) ∧
    peek r.mem (c.a.actions+16) = word (ShellEvent.newCount c.a.q.action) ∧
    a.mem = r.mem ∧
    v.mem = (poke (poke a.mem (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)) ∧
    w.mem = (poke (poke (poke (poke (poke (poke v.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0)) (c.frame+88) (word c.a.q.id.length)) ∧
    Descriptor c.a (peek w.mem) c.work ∧
      Copy.ARM64.readJob w = jobWords c.a ∧
      ptr u = 0 ∧
      CopyView c.a w.mem.read8 u.mem.read8 ∧ Delivered c.a (u.mem.read8)
  else disconnected c.a.q = none ∧ u.mem = r.mem


end Libp2p.PeerDown.ARM64
