import Models.ConnTeardownRISCV64Packet
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure KillSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.kill
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.killRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+64)
  actions : t.regs.get? .x12 = some (c.a.actions)

def killCallEvents (c : Call) : List Observation :=
  [event c.base 88]

structure SearchSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.search
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.searchRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+64)
  output : t.regs.get? .x12 = some (c.frame+80)

def searchCallEvents (c : Call) : List Observation :=
  [event c.base 112]

structure RestartSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.restart
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.restartRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+64)

def restartCallEvents (c : Call) : List Observation :=
  [event c.base 142]

structure DepartSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.depart
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.departRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+64)
  actions : t.regs.get? .x12 = some (c.a.actions)

def departCallEvents (c : Call) : List Observation :=
  [event c.base 162]

structure ReserveSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.reserve
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.reserveRet
  state : t.regs.get? .x10 = some (c.a.actions)
  request : t.regs.get? .x11 = some (c.frame+64)

def reserveCallEvents (c : Call) : List Observation :=
  [event c.base 179]

structure ReleaseSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.release
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.releaseRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+64)

def releaseCallEvents (c : Call) : List Observation :=
  [event c.base 200]


end Libp2p.ConnTeardown.RISCV64
