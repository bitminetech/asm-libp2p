import Requirements.ConnTeardownRISCV64Execution
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def KillPair (c : Call) (p : Mapping) (w : StreamKill.Request) (a b : Checkpoint) :=
  StreamKill.RISCV64.Run (c.victim w) p a.1 a.2 ∧ StreamKill.RISCV64.Run (c.victim w) p b.1 b.2 ∧
    a.2.regs.get? .x10 = b.2.regs.get? .x10

def UpPair (c : Call) (p : Mapping) (a b : Checkpoint) :=
  GossipPeerUp.RISCV64.Chain (c.up c.a.q.up) p a.1 a.2 (GossipPeerUp.RISCV64.route (c.up c.a.q.up)) ∧
    GossipPeerUp.RISCV64.Chain (c.up c.a.q.up) p b.1 b.2 (GossipPeerUp.RISCV64.route (c.up c.a.q.up))

def DownPair (c : Call) (p : Mapping) (a b : Checkpoint) :=
  let child := c.leave c.a.q.down
  ∃ xs plan d f, PeerDown.RISCV64.Execution p child a.1 xs plan d a.2 ∧ PeerDown.RISCV64.Execution p child b.1 xs plan f b.2 ∧
    ShellEvent.RISCV64.publicTrace (child.base-79920) child.a.actions child.work child.a.q.action = ShellEvent.RISCV64.publicTrace (child.base-79920) child.a.actions child.work child.a.q.action ∧
    (ShellEvent.Fits child.a.q.action → Copy.RISCV64.callTrace (Copy.RISCV64.readCopyJob p d.job child.work) child.a.source child.a.target = Copy.RISCV64.callTrace (Copy.RISCV64.readCopyJob p f.job child.work) child.a.source child.a.target ∧
      Copy.RISCV64.callAccess (Copy.RISCV64.readCopyJob p d.job child.work) child.work child.a.source child.a.target = Copy.RISCV64.callAccess (Copy.RISCV64.readCopyJob p f.job child.work) child.work child.a.source child.a.target) ∧
    (¬PeerDown.retained child.a.q → PeerRelease.RISCV64.publicTrace (child.base-57904) child.work child.a.child.cell child.a.peer child.a.q.release = PeerRelease.RISCV64.publicTrace (child.base-57904) child.work child.a.child.cell child.a.peer child.a.q.release)

def SearchPair (c : Call) (p : Mapping) (a b : Checkpoint) :=
  PeerOther.RISCV64.events p a.1 c.search c.a.state (c.frame+64) (c.frame+80) c.a.q.connections (conn c.a.q) c.a.q.entries =
    PeerOther.RISCV64.events p b.1 c.search c.a.state (c.frame+64) (c.frame+80) c.a.q.connections (conn c.a.q) c.a.q.entries

def ActionPair (c : Call) (_p : Mapping) (a b : Checkpoint) :=
  ActionReserve.RISCV64.Run a.1 a.2 c.reserve c.a.actions (c.frame+64) c.reserveRet (reservation c.a.q) ∧
    ActionReserve.RISCV64.Run b.1 b.2 c.reserve c.a.actions (c.frame+64) c.reserveRet (reservation c.a.q)

def FreePair (c : Call) (_p : Mapping) (a b : Checkpoint) :=
  HeapFree.RISCV64.Run (c.rx c.a.q.rx) a.1 a.2 ∧
    HeapFree.RISCV64.Run (c.rx c.a.q.rx) b.1 b.2


def StreamPairs (c : Call) (p : Mapping) : List StreamKill.Request → RouteLog → RouteLog → Prop
  | [], [], [] => True
  | w::ws, a::as', b::bs' => KillPair c p w a b ∧ StreamPairs c p ws as' bs'
  | _, _, _ => False

def RoutePairs (c : Call) (p : Mapping) : RouteLog → RouteLog → Prop
  | [], [] => True
  | [a], [b] => ActionPair c p a b
  | [a,d], [b,f] => SearchPair c p a b ∧
    if alternate c.a.q = 0 then DownPair c p d f else UpPair c p d f
  | _, _ => False

def SameTrace (c : Call) (p : Mapping) (x y : Report) :=
  StreamPairs c p c.a.q.streams x.streams y.streams ∧ RoutePairs c p x.route y.route ∧
    FreePair c p x.release y.release

def PublicTraceClaim : Prop := ∀ c p s t, Entry c p s → Entry c p t →
  ∃ xs ys u v, Execution c p s xs u ∧ Execution c p t ys v ∧ SameTrace c p xs ys

end Libp2p.ConnTeardown.RISCV64
