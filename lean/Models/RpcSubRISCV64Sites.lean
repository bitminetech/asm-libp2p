import Models.RpcSubRISCV64Entry
noncomputable section

namespace Libp2p.RpcSub.RISCV64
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
  [event c.base 35]

structure DigestSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.digest
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.digestRet
  state : t.regs.get? .x10 = some (c.frame+208)
  request : t.regs.get? .x11 = some (c.frame+192)
  output : t.regs.get? .x12 = some (c.frame+200)

def digestCallEvents (c : Call) : List Observation :=
  [event c.base 96]

structure FindSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.find
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.findRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+192)
  output : t.regs.get? .x12 = some (c.frame+464)

def findCallEvents (c : Call) : List Observation :=
  [event c.base 100]

structure NotifySite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.notify
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.notifyRet
  state : t.regs.get? .x10 = some (c.a.actions)
  request : t.regs.get? .x11 = some (c.frame+176)
  output : t.regs.get? .x12 = some (c.frame+48)

def notifyCallEvents (c : Call) : List Observation :=
  [event c.base 145]

structure RemoveSite (c : Call) (x y : Word) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.remove
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.removeRet
  state : t.regs.get? .x10 = some (x)
  request : t.regs.get? .x11 = some (y)
  output : t.regs.get? .x12 = some (c.a.now)
  time : t.regs.get? .x13 = some (c.a.state+920)
  gprs : ScoreInvalid.RISCV64.Initialized t

def removeCallEvents (c : Call) : List Observation :=
  [event c.base 198,
   event c.base 199,
   event c.base 200,
   event c.base 201,
   event c.base 202,
   event c.base 203,
   event c.base 204,
   event c.base 205,
   event c.base 206,
   event c.base 207,
   event c.base 208,
   event c.base 209]


end Libp2p.RpcSub.RISCV64
