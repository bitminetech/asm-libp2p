import Requirements.OnDisconnectARM64Execution

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def SearchPair (c : Call) (a b : State) :=
  Peer.ARM64.fullTrace c.search a c.a.q.peers =
  Peer.ARM64.fullTrace c.search b c.a.q.peers

def OtherPair (c : Call) (r : Round) (a b : State) :=
  PeerOther.ARM64.events c.other a (first c.a.q) c.a.q.connections r.entries =
    PeerOther.ARM64.events c.other b (first c.a.q) c.a.q.connections r.entries


def RoundPair (c : Call) (r : Round) (x y : Record) :=
  OtherPair c r x.1 y.1 ∧
  ConnClose.ARM64.SameTrace (c.inner r.request) x.2 y.2

def Pairs (c : Call)  : List Round → List Record → List Record → Prop
  | [], [x], [y] => RoundPair c c.a.q.last x y
  | r :: rs, x::xs, y::ys => RoundPair c r x y ∧ Pairs c rs xs ys
  | _, _, _ => False

def SameTrace (c : Call) (x y : Report) :=
  SearchPair c x.1 y.1 ∧
  (if lookup c.a.q = 0 then x.2 = [] ∧ y.2 = [] else Pairs c c.a.q.secondary x.2 y.2)

def PublicTraceClaim : Prop := ∀ c s t, Entry c s → Entry c t →
  ∃ xs ys u v, Execution c s xs u ∧ Execution c t ys v ∧ SameTrace c xs ys

end Libp2p.OnDisconnect.ARM64
