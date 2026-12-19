import Requirements.ConnTeardownARM64Execution

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def KillPair (c : Call) (w : StreamKill.Request) (a b : Checkpoint) :=
  StreamKill.ARM64.entry c.kill a.1 w = StreamKill.ARM64.entry c.kill b.1 w ∧
    StreamKill.ARM64.exitPath c.kill a.1 = StreamKill.ARM64.exitPath c.kill b.1 ∧
    ∃ records, StreamKill.ARM64.Traced c.kill a.1 a.2 w records ∧
      StreamKill.ARM64.Traced c.kill b.1 b.2 w records

def UpPair (c : Call) (a b : Checkpoint) :=
  GossipPeerUp.ARM64.Matched c.restart a.1 b.1 c.a.q.up c.a.q.up a.1 b.1 a.2 b.2 (GossipPeerUp.ARM64.route c.a.q.up)

def DownPair (c : Call) (a b : Checkpoint) :=
  let child := c.leave c.a.q.down
  ∃ xs plan d f, PeerDown.ARM64.Execution child a.1 xs plan d a.2 ∧ PeerDown.ARM64.Execution child b.1 xs plan f b.2 ∧
    ShellEvent.ARM64.events (child.base-88544) d.reserveIn child.a.q.action = ShellEvent.ARM64.events (child.base-88544) f.reserveIn child.a.q.action ∧
    (ShellEvent.Fits child.a.q.action → Copy.ARM64.callTrace (child.base-90320) d.job = Copy.ARM64.callTrace (child.base-90320) f.job) ∧
    (¬PeerDown.retained child.a.q → PeerRelease.ARM64.events (child.base-57824) d.releaseIn child.a.q.release = PeerRelease.ARM64.events (child.base-57824) f.releaseIn child.a.q.release)

def SearchPair (c : Call) (a b : Checkpoint) :=
  PeerOther.ARM64.events c.search a.1 (conn c.a.q) c.a.q.connections c.a.q.entries =
    PeerOther.ARM64.events c.search b.1 (conn c.a.q) c.a.q.connections c.a.q.entries

def ActionPair (c : Call) (a b : Checkpoint) :=
  ShellEvent.ARM64.events c.reserve a.1 (reservation c.a.q) =
    ShellEvent.ARM64.events c.reserve b.1 (reservation c.a.q)

def FreePair (c : Call) (a b : Checkpoint) :=
  HeapFree.ARM64.events c.release a.1 c.a.q.rx =
    HeapFree.ARM64.events c.release b.1 c.a.q.rx


def StreamPairs (c : Call) : List StreamKill.Request → RouteLog → RouteLog → Prop
  | [], [], [] => True
  | w::ws, a::as', b::bs' => KillPair c w a b ∧ StreamPairs c ws as' bs'
  | _, _, _ => False

def RoutePairs (c : Call) : RouteLog → RouteLog → Prop
  | [], [] => True
  | [a], [b] => ActionPair c a b
  | [a,d], [b,f] => SearchPair c a b ∧
    if alternate c.a.q = 0 then DownPair c d f else UpPair c d f
  | _, _ => False

def SameTrace (c : Call) (x y : Report) :=
  StreamPairs c c.a.q.streams x.streams y.streams ∧ RoutePairs c x.route y.route ∧
    FreePair c x.release y.release

def PublicTraceClaim : Prop := ∀ c s t, Entry c s → Entry c t →
  ∃ xs ys u v, Execution c s xs u ∧ Execution c t ys v ∧ SameTrace c xs ys

end Libp2p.ConnTeardown.ARM64
