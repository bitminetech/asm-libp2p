import Models.RpcMsgRISCV64Entry
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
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
  [event c.base 36]

structure DigestSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.digest
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.digestRet
  state : t.regs.get? .x10 = some (c.frame+208)
  request : t.regs.get? .x11 = some (c.frame+192)
  output : t.regs.get? .x12 = some (c.frame+200)

def digestCallEvents (c : Call) : List Observation :=
  [event c.base 92]

structure FindSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.find
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.findRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+192)
  output : t.regs.get? .x12 = some (c.frame+464)

def findCallEvents (c : Call) : List Observation :=
  [event c.base 96]

structure InvalidSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.invalid
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.invalidRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+96)
  gprs : ScoreInvalid.RISCV64.Initialized t

def invalidCallEvents (c : Call) : List Observation :=
  [event c.base 122,
   event c.base 123,
   event c.base 124,
   event c.base 125,
   event c.base 126,
   event c.base 127,
   event c.base 128,
   event c.base 129,
   event c.base 130,
   event c.base 131,
   event c.base 132,
   event c.base 133,
   event c.base 134,
   event c.base 135]

structure AllocSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.alloc
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.allocRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+80)
  output : t.regs.get? .x12 = some (c.frame+472)

def allocCallEvents (c : Call) : List Observation :=
  [event c.base 175]


end Libp2p.RpcMsg.RISCV64
