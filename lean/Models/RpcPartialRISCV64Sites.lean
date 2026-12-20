import Models.RpcPartialRISCV64Entry
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure NextFieldSite (c : Call) (x : Word) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.nextField
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.nextFieldRet
  state : t.regs.get? .x10 = some (x)
  request : t.regs.get? .x11 = some (c.frame+144)

def nextFieldCallEvents (c : Call) : List Observation :=
  [event c.base 45]

structure DigestSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.digest
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.digestRet
  state : t.regs.get? .x10 = some (c.frame+208)
  request : t.regs.get? .x11 = some (c.frame+192)
  output : t.regs.get? .x12 = some (c.frame+200)

def digestCallEvents (c : Call) : List Observation :=
  [event c.base 104]

structure FindSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.find
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.findRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+192)
  output : t.regs.get? .x12 = some (c.frame+464)

def findCallEvents (c : Call) : List Observation :=
  [event c.base 108]

structure ReserveSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.reserve
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.reserveRet
  state : t.regs.get? .x10 = some (c.a.actions)
  request : t.regs.get? .x11 = some (c.frame+472)

def reserveCallEvents (c : Call) : List Observation :=
  [event c.base 153]


end Libp2p.RpcPartial.RISCV64
