import Models.YamuxFrameARM64Entry

namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure ChooseSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.choose
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.chooseRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64
  output : t.readReg64 .x2 = c.frame+88

def chooseCallEvents (c : Call) : List Observation :=
  [(c.base+324,[])]

structure SlotIndexSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.slotIndex
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.slotIndexRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+88
  output : t.readReg64 .x2 = c.frame+96

def slotIndexCallEvents (c : Call) : List Observation :=
  [(c.base+376,[])]

structure FinishFrameSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.finishFrame
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.finishFrameRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64
  actions : t.readReg64 .x2 = c.a.actions

def finishFrameCallEvents (c : Call) : List Observation :=
  [(c.base+816,[])]

structure FailSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.fail
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.failRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.a.input
  actions : t.readReg64 .x2 = c.a.actions
  time : t.readReg64 .x3 = c.a.now

def failCallEvents (c : Call) : List Observation :=
  [(c.base+1036,[])]


end Libp2p.YamuxFrame.ARM64
