import Models.RpcMsgARM64Entry

namespace Libp2p.RpcMsg.ARM64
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
  [(c.base+148,[])]

structure DigestSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.digest
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.digestRet
  state : t.readReg64 .x0 = c.frame+208
  request : t.readReg64 .x1 = c.frame+192
  output : t.readReg64 .x2 = c.frame+200

def digestCallEvents (c : Call) : List Observation :=
  [(c.base+384,[])]

structure FindSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.find
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.findRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+192
  output : t.readReg64 .x2 = c.frame+464

def findCallEvents (c : Call) : List Observation :=
  [(c.base+400,[])]

structure InvalidSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.invalid
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.invalidRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+96

def invalidCallEvents (c : Call) : List Observation :=
  [(c.base+516,[])]

structure AllocSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.alloc
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.allocRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+80
  output : t.readReg64 .x2 = c.frame+472

def allocCallEvents (c : Call) : List Observation :=
  [(c.base+688,[])]


end Libp2p.RpcMsg.ARM64
