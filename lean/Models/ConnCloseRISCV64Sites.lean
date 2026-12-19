import Models.ConnCloseRISCV64Entry
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure TeardownSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.teardown
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.teardownRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.a.input)
  actions : t.regs.get? .x12 = some (c.a.actions)
  time : t.regs.get? .x13 = some (c.a.now)

def teardownCallEvents (c : Call) : List Observation :=
  [event c.base 13]

structure MakehandleSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.makeHandle
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.makeHandleRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some ((c.a.input + 8))
  output : t.regs.get? .x12 = some (c.frame+48)

def makeHandleCallEvents (c : Call) : List Observation :=
  [event c.base 27]

structure SendSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.send
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.sendRet
  state : t.regs.get? .x10 = some (c.a.connection)
  request : t.regs.get? .x11 = some (c.a.actions)
  output : t.regs.get? .x12 = some (c.frame+48)

def sendCallEvents (c : Call) : List Observation :=
  [event c.base 34]


end Libp2p.ConnClose.RISCV64
