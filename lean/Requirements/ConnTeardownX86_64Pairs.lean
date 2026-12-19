import Requirements.ConnTeardownX86_64Execution
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def KillPair (rights : Rights) (c : Call) (w : StreamKill.Request) (a b : Checkpoint) :=
  StreamKill.X86_64.entry c.kill a.1 w = StreamKill.X86_64.entry c.kill b.1 w ∧
    StreamKill.X86_64.exitPath c.kill a.1 = StreamKill.X86_64.exitPath c.kill b.1 ∧
    ∃ records, StreamKill.X86_64.Traced rights c.kill a.1 a.2 w records ∧
      StreamKill.X86_64.Traced rights c.kill b.1 b.2 w records

def UpPair (rights : Rights) (c : Call) (a b : Checkpoint) :=
  GossipPeerUp.X86_64.Matched rights c.restart a.1 b.1 c.a.q.up c.a.q.up a.1 b.1 a.2 b.2 (GossipPeerUp.X86_64.route c.a.q.up)

def DownPair (rights : Rights) (c : Call) (a b : Checkpoint) :=
  let child := c.leave c.a.q.down
  ∃ xs plan d f, PeerDown.X86_64.Execution rights child a.1 xs plan d a.2 ∧ PeerDown.X86_64.Execution rights child b.1 xs plan f b.2 ∧
    ActionReserve.X86_64.events (child.base-92816) d.reserveIn child.a.q.action = ActionReserve.X86_64.events (child.base-92816) f.reserveIn child.a.q.action ∧
    (ShellEvent.Fits child.a.q.action → Copy.X86_64.Trace d.job = Copy.X86_64.Trace f.job) ∧
    (¬PeerDown.retained child.a.q → PeerRelease.X86_64.events (child.base-61152) d.releaseIn child.a.q.release = PeerRelease.X86_64.events (child.base-61152) f.releaseIn child.a.q.release)

def SearchPair (_rights : Rights) (c : Call) (a b : Checkpoint) :=
  PeerOther.X86_64.events c.search a.1 c.a.q.connections (conn c.a.q) c.a.q.entries =
    PeerOther.X86_64.events c.search b.1 c.a.q.connections (conn c.a.q) c.a.q.entries

def ActionPair (_rights : Rights) (c : Call) (a b : Checkpoint) :=
  ActionReserve.X86_64.events c.reserve a.1 (reservation c.a.q) =
    ActionReserve.X86_64.events c.reserve b.1 (reservation c.a.q)

def FreePair (_rights : Rights) (c : Call) (a b : Checkpoint) :=
  HeapFree.X86_64.events c.release a.1 c.a.q.rx =
    HeapFree.X86_64.events c.release b.1 c.a.q.rx


def StreamPairs (rights : Rights) (c : Call) : List StreamKill.Request → RouteLog → RouteLog → Prop
  | [], [], [] => True
  | w::ws, a::as', b::bs' => KillPair rights c w a b ∧ StreamPairs rights c ws as' bs'
  | _, _, _ => False

def RoutePairs (rights : Rights) (c : Call) : RouteLog → RouteLog → Prop
  | [], [] => True
  | [a], [b] => ActionPair rights c a b
  | [a,d], [b,f] => SearchPair rights c a b ∧
    if alternate c.a.q = 0 then DownPair rights c d f else UpPair rights c d f
  | _, _ => False

def SameTrace (rights : Rights) (c : Call) (x y : Report) :=
  StreamPairs rights c c.a.q.streams x.streams y.streams ∧ RoutePairs rights c x.route y.route ∧
    FreePair rights c x.release y.release

def PublicTraceClaim : Prop := ∀ rights c s t, Entry rights c s → Entry rights c t →
  ∃ xs ys u v, Execution rights c s xs u ∧ Execution rights c t ys v ∧ SameTrace rights c xs ys

end Libp2p.ConnTeardown.X86_64
