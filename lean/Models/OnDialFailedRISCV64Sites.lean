import Models.OnDialFailedRISCV64Entry
noncomputable section

namespace Libp2p.OnDialFailed.RISCV64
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
  [event c.base 6]

structure TeardownSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.teardown
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.teardownRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+40)
  actions : t.regs.get? .x12 = some (c.a.actions)
  time : t.regs.get? .x13 = some (c.a.now)

def teardownCallEvents (c : Call) : List Observation :=
  [event c.base 25]

structure ReleaseSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.release
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.releaseRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+48)

def releaseCallEvents (c : Call) : List Observation :=
  [event c.base 28]


end Libp2p.OnDialFailed.RISCV64
