import Requirements.ConnCloseRISCV64Execution
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def HandlePair (c : Call) (a b : Checkpoint) :=
  ConnHandle.RISCV64.Run c.lookup a.1 a.2 ∧ ConnHandle.RISCV64.Run c.lookup b.1 b.2

def SendPair (c : Call) (a b : Checkpoint) :=
  ConnSendClose.RISCV64.Run (c.notify c.a.q.send) a.1 a.2 ∧ ConnSendClose.RISCV64.Run (c.notify c.a.q.send) b.1 b.2

def SameTrace (c : Call) (p : Mapping) : Report → Report → Prop
  | none, none => True
  | some a, some b =>
    ConnTeardown.RISCV64.SameTrace (c.inner c.a.q.close) p a.teardown.2.1 b.teardown.2.1 ∧
    HandlePair c a.handle b.handle ∧ SendPair c a.send b.send
  | _, _ => False

def PublicTraceClaim : Prop := ∀ c p s t, Entry c p s → Entry c p t →
  ∃ xs ys u v, Execution c p s xs u ∧ Execution c p t ys v ∧ SameTrace c p xs ys

end Libp2p.ConnClose.RISCV64
