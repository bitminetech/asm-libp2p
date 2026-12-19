import Models.QDialFailedRISCV64Entry
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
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

structure ReasonSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.reason
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.reasonRet
  state : t.regs.get? .x10 = some ((c.a.input + 8))
  request : t.regs.get? .x11 = some (c.frame+40)

def reasonCallEvents (c : Call) : List Observation :=
  [event c.base 22]

structure TeardownSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.teardown
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.teardownRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+40)
  actions : t.regs.get? .x12 = some (c.a.actions)
  time : t.regs.get? .x13 = some (c.a.now)

def teardownCallEvents (c : Call) : List Observation :=
  [event c.base 27]

structure ReleaseSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.release
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.releaseRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+48)

def releaseCallEvents (c : Call) : List Observation :=
  [event c.base 30]


end Libp2p.QDialFailed.RISCV64
