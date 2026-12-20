import Models.RpcPartialARM64Entry

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure NextFieldSite (c : Call) (x : Word) (t : State) : Prop where
  pc : t.pc = c.nextField
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.nextFieldRet
  state : t.readReg64 .x0 = x
  request : t.readReg64 .x1 = c.frame+144

def nextFieldCallEvents (c : Call) : List Observation :=
  [(c.base+188,[])]

structure DigestSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.digest
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.digestRet
  state : t.readReg64 .x0 = c.frame+208
  request : t.readReg64 .x1 = c.frame+192
  output : t.readReg64 .x2 = c.frame+200

def digestCallEvents (c : Call) : List Observation :=
  [(c.base+440,[])]

structure FindSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.find
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.findRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+192
  output : t.readReg64 .x2 = c.frame+464

def findCallEvents (c : Call) : List Observation :=
  [(c.base+456,[])]

structure ReserveSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.reserve
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.reserveRet
  state : t.readReg64 .x0 = c.a.actions
  request : t.readReg64 .x1 = c.frame+472

def reserveCallEvents (c : Call) : List Observation :=
  [(c.base+644,[])]


end Libp2p.RpcPartial.ARM64
