import Requirements.ConnCloseX86_64Execution
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def HandlePair (c : Call) (a b : Checkpoint) :=
  ConnHandle.X86_64.trace c.makeHandle a.1 c.a.q.pick = ConnHandle.X86_64.trace c.makeHandle b.1 c.a.q.pick

def SendPair (c : Call) (a b : Checkpoint) :=
  ConnSendClose.X86_64.events c.send a.1 c.a.q.send = ConnSendClose.X86_64.events c.send b.1 c.a.q.send

def SameTrace (rights : Rights) (c : Call) : Report → Report → Prop
  | none, none => True
  | some a, some b =>
    ConnTeardown.X86_64.SameTrace rights (c.inner c.a.q.close) a.teardown.2.1 b.teardown.2.1 ∧
    HandlePair c a.handle b.handle ∧ SendPair c a.send b.send
  | _, _ => False

def PublicTraceClaim : Prop := ∀ rights c s t, Entry rights c s → Entry rights c t →
  ∃ xs ys u v, Execution rights c s xs u ∧ Execution rights c t ys v ∧ SameTrace rights c xs ys

end Libp2p.ConnClose.X86_64
