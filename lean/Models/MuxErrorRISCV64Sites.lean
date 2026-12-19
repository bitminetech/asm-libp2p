import Models.MuxErrorRISCV64Entry
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure CloseSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.close
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.closeRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+16)
  actions : t.regs.get? .x12 = some (c.a.actions)
  time : t.regs.get? .x13 = some (c.a.now)

def closeCallEvents (c : Call) : List Observation :=
  [event c.base 7]


end Libp2p.MuxError.RISCV64
