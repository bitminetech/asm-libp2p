import Requirements.MuxErrorRISCV64Execution
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def SameTrace (c : Call) (p : Mapping) (x y : Report) :=
  ConnClose.RISCV64.SameTrace (c.inner (request c.a.q)) p x y

def PublicTraceClaim : Prop := ∀ c p s t, Entry c p s → Entry c p t →
  ∃ xs ys u v, Execution c p s xs u ∧ Execution c p t ys v ∧ SameTrace c p xs ys

end Libp2p.MuxError.RISCV64
