import Requirements.OnDisconnectX86_64Execution
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def SearchPair (c : Call) (a b : Cpu) :=
  Peer.X86_64.trace c.search a c.a.q.peers =
  Peer.X86_64.trace c.search b c.a.q.peers

def OtherPair (_rights : Rights) (c : Call) (r : Round) (a b : Cpu) :=
  PeerOther.X86_64.events c.other a c.a.q.connections (first c.a.q) r.entries =
    PeerOther.X86_64.events c.other b c.a.q.connections (first c.a.q) r.entries


def RoundPair (rights : Rights) (c : Call) (r : Round) (x y : Record) :=
  OtherPair rights c r x.1 y.1 ∧
  ConnClose.X86_64.SameTrace rights (c.inner r.request) x.2 y.2

def Pairs (rights : Rights) (c : Call)  : List Round → List Record → List Record → Prop
  | [], [x], [y] => RoundPair rights c c.a.q.last x y
  | r :: rs, x::xs, y::ys => RoundPair rights c r x y ∧ Pairs rights c rs xs ys
  | _, _, _ => False

def SameTrace (rights : Rights) (c : Call) (x y : Report) :=
  SearchPair c x.1 y.1 ∧
  (if lookup c.a.q = 0 then x.2 = [] ∧ y.2 = [] else Pairs rights c c.a.q.secondary x.2 y.2)

def PublicTraceClaim : Prop := ∀ rights c s t, Entry rights c s → Entry rights c t →
  ∃ xs ys u v, Execution rights c s xs u ∧ Execution rights c t ys v ∧ SameTrace rights c xs ys

end Libp2p.OnDisconnect.X86_64
