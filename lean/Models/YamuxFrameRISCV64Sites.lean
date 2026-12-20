import Models.YamuxFrameRISCV64Entry
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure ChooseSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.choose
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.chooseRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+64)
  output : t.regs.get? .x12 = some (c.frame+88)

def chooseCallEvents (c : Call) : List Observation :=
  [event c.base 79]

structure SlotIndexSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.slotIndex
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.slotIndexRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+88)
  output : t.regs.get? .x12 = some (c.frame+96)

def slotIndexCallEvents (c : Call) : List Observation :=
  [event c.base 91]

structure FinishFrameSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.finishFrame
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.finishFrameRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+64)
  actions : t.regs.get? .x12 = some (c.a.actions)

def finishFrameCallEvents (c : Call) : List Observation :=
  [event c.base 197]

structure FailSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.fail
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.failRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.a.input)
  actions : t.regs.get? .x12 = some (c.a.actions)
  time : t.regs.get? .x13 = some (c.a.now)

def failCallEvents (c : Call) : List Observation :=
  [event c.base 249]


end Libp2p.YamuxFrame.RISCV64
