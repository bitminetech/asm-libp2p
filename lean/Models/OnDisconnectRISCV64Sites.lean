import Models.OnDisconnectRISCV64Entry
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure SearchSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.search
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.searchRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.a.input)
  output : t.regs.get? .x12 = some (c.frame+48)

def searchCallEvents (c : Call) : List Observation :=
  [event c.base 7]

structure OtherSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.other
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.otherRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+64)
  output : t.regs.get? .x12 = some (c.frame+80)

def otherCallEvents (c : Call) : List Observation :=
  [event c.base 28]

structure CloseSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.close
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.closeRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+40)
  actions : t.regs.get? .x12 = some (c.a.actions)
  time : t.regs.get? .x13 = some (c.a.now)

def closeCallEvents (c : Call) : List Observation :=
  [event c.base 37]


end Libp2p.OnDisconnect.RISCV64
