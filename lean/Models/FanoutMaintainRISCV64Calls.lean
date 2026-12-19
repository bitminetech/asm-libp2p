import Models.FanoutMaintainRISCV64Trace
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure ScanRun (c : Call) (p : Mapping) (k : Word) (q : Candidates.Request) (t u : Machine) : Prop where
  entry : Candidates.RISCV64.OnBoard.Boundary (c.scan k q) p t
  link : t.regs.get? .x1 = some k
  ran : Candidates.RISCV64.Run (c.scan k q) p t u
  events : Candidates.RISCV64.Segment c.candidates k t (Candidates.RISCV64.events (c.scan k q)) u

end Libp2p.FanoutMaintain.RISCV64
