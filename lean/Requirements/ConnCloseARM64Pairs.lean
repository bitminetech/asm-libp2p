import Requirements.ConnCloseARM64Execution

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def HandlePair (c : Call) (a b : Checkpoint) :=
  ConnHandle.ARM64.fullTrace c.makeHandle a.1 c.a.q.pick = ConnHandle.ARM64.fullTrace c.makeHandle b.1 c.a.q.pick

def SendPair (c : Call) (a b : Checkpoint) :=
  ConnSendClose.ARM64.events c.send a.1 c.a.q.send = ConnSendClose.ARM64.events c.send b.1 c.a.q.send

def SameTrace (c : Call) : Report → Report → Prop
  | none, none => True
  | some a, some b =>
    ConnTeardown.ARM64.SameTrace (c.inner c.a.q.close) a.teardown.2.1 b.teardown.2.1 ∧
    HandlePair c a.handle b.handle ∧ SendPair c a.send b.send
  | _, _ => False

def PublicTraceClaim : Prop := ∀ c s t, Entry c s → Entry c t →
  ∃ xs ys u v, Execution c s xs u ∧ Execution c t ys v ∧ SameTrace c xs ys

end Libp2p.ConnClose.ARM64
