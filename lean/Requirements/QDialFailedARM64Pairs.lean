import Requirements.QDialFailedARM64Execution

namespace Libp2p.QDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def SearchPair (c : Call) (a b : Checkpoint) :=
  Conn.ARM64.fullTrace c.search a.1 c.a.q.lookup.geometry =
  Conn.ARM64.fullTrace c.search b.1 c.a.q.lookup.geometry

def ReleasePair (c : Call) (a b : Checkpoint) :=
  ConnFree.ARM64.events c.release a.1 c.a.q.free =
  ConnFree.ARM64.events c.release b.1 c.a.q.free

def ReasonPair (c : Call) (a b : Checkpoint) :=
  QReason.ARM64.callTrace c.reason a.1 = QReason.ARM64.callTrace c.reason b.1

def PhasePair (c : Call) : Option Nested → Option Nested → Prop
  | none,none => True
  | some (a,_,x,_),some (b,_,y,_) => ReasonPair c a b ∧ ConnTeardown.ARM64.SameTrace (c.inner c.a.q.close) x y
  | _,_ => False

def FreePair (c : Call) : Option Checkpoint → Option Checkpoint → Prop
  | none,none => True
  | some a,some b => ReleasePair c a b
  | _,_ => False

def SameTrace (c : Call) (x y : Report) :=
  SearchPair c x.search y.search ∧ PhasePair c x.teardown y.teardown ∧
    FreePair c x.release y.release

def PublicTraceClaim : Prop := ∀ c s t, Entry c s → Entry c t →
  ∃ xs ys u v, Execution c s xs u ∧ Execution c t ys v ∧ SameTrace c xs ys

end Libp2p.QDialFailed.ARM64
