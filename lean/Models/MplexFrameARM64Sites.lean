import Models.MplexFrameARM64Entry

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure FindSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.find
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.findRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64
  output : t.readReg64 .x2 = c.frame+88

def findCallEvents (c : Call) : List Observation :=
  [(c.base+148,[])]

structure CreateSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.create
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.createRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64
  output : t.readReg64 .x2 = c.frame+88

def createCallEvents (c : Call) : List Observation :=
  [(c.base+204,[])]

structure ResetSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.reset
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.resetRet
  state : t.readReg64 .x0 = c.a.connection+1632
  request : t.readReg64 .x1 = c.frame+64

def resetCallEvents (c : Call) : List Observation :=
  [(c.base+264,[])]

structure SlotIndexSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.slotIndex
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.slotIndexRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+88
  output : t.readReg64 .x2 = c.frame+96

def slotIndexCallEvents (c : Call) : List Observation :=
  [(c.base+292,[])]

structure FinishFrameSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.finishFrame
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.finishFrameRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64
  actions : t.readReg64 .x2 = c.a.actions

def finishFrameCallEvents (c : Call) : List Observation :=
  [(c.base+740,[])]

structure FailSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.fail
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.failRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.a.input
  actions : t.readReg64 .x2 = c.a.actions
  time : t.readReg64 .x3 = c.a.now

def failCallEvents (c : Call) : List Observation :=
  [(c.base+764,[])]


end Libp2p.MplexFrame.ARM64
