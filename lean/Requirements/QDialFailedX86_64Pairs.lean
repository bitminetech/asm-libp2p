import Requirements.QDialFailedX86_64Execution
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.QDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def SearchPair (c : Call) (a b : Checkpoint) :=
  Conn.X86_64.trace c.search a.1 c.a.q.lookup.geometry =
  Conn.X86_64.trace c.search b.1 c.a.q.lookup.geometry

def ReleasePair (c : Call) (a b : Checkpoint) :=
  ConnFree.X86_64.events c.release a.1 c.a.q.free =
  ConnFree.X86_64.events c.release b.1 c.a.q.free

def ReasonPair (c : Call) (a b : Checkpoint) :=
  QReason.X86_64.callTrace c.reason a.1 = QReason.X86_64.callTrace c.reason b.1

def PhasePair (rights : Rights) (c : Call) : Option Nested → Option Nested → Prop
  | none,none => True
  | some (a,_,x,_),some (b,_,y,_) => ReasonPair c a b ∧ ConnTeardown.X86_64.SameTrace rights (c.inner c.a.q.close) x y
  | _,_ => False

def FreePair (c : Call) : Option Checkpoint → Option Checkpoint → Prop
  | none,none => True
  | some a,some b => ReleasePair c a b
  | _,_ => False

def SameTrace (rights : Rights) (c : Call) (x y : Report) :=
  SearchPair c x.search y.search ∧ PhasePair rights c x.teardown y.teardown ∧
    FreePair c x.release y.release

def PublicTraceClaim : Prop := ∀ rights c s t, Entry rights c s → Entry rights c t →
  ∃ xs ys u v, Execution rights c s xs u ∧ Execution rights c t ys v ∧ SameTrace rights c xs ys

end Libp2p.QDialFailed.X86_64
