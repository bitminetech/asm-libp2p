import Models.CtlPruneRISCV64Parse
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure ScanRun (c : Call) (p : Mapping) (pos : Nat) (t u : Machine) (xs : List PbNext.Label) : Prop where
  entry : PbNext.RISCV64.Boundary (c.scan pos) p t
  schedule : PbNext.Schedule (next c.a.q pos) xs
  ran : PbNext.RISCV64.Run (c.scan pos) p t u
  steps : PbNext.RISCV64.Segment c.decoder (c.base+92) t (PbNext.RISCV64.events (c.scan pos) xs) u

end Libp2p.CtlPrune.RISCV64
