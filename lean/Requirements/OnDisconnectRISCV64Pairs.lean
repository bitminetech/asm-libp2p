import Requirements.OnDisconnectRISCV64Execution
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def SearchPair (c : Call) (p : Mapping) (a b : Machine) :=
  Peer.RISCV64.trace c.peerSearch p a =
  Peer.RISCV64.trace c.peerSearch p b

def OtherPair (c : Call) (p : Mapping) (r : Round) (a b : Machine) :=
  PeerOther.RISCV64.events p a c.other c.a.state (c.frame+64) (c.frame+80) c.a.q.connections (first c.a.q) r.entries =
    PeerOther.RISCV64.events p b c.other c.a.state (c.frame+64) (c.frame+80) c.a.q.connections (first c.a.q) r.entries


def RoundPair (c : Call) (p : Mapping) (r : Round) (x y : Record) :=
  OtherPair c p r x.1 y.1 ∧
  ConnClose.RISCV64.SameTrace (c.inner r.request) p x.2 y.2

def Pairs (c : Call) (p : Mapping)  : List Round → List Record → List Record → Prop
  | [], [x], [y] => RoundPair c p c.a.q.last x y
  | r :: rs, x::xs, y::ys => RoundPair c p r x y ∧ Pairs c p rs xs ys
  | _, _, _ => False

def SameTrace (c : Call) (p : Mapping) (x y : Report) :=
  SearchPair c p x.1 y.1 ∧
  (if lookup c.a.q = 0 then x.2 = [] ∧ y.2 = [] else Pairs c p c.a.q.secondary x.2 y.2)

def PublicTraceClaim : Prop := ∀ c p s t, Entry c p s → Entry c p t →
  ∃ xs ys u v, Execution c p s xs u ∧ Execution c p t ys v ∧ SameTrace c p xs ys

end Libp2p.OnDisconnect.RISCV64
