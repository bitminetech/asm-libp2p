import Models.ConnCloseARM64Entry

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure TeardownSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.teardown
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.teardownRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.a.input
  actions : t.readReg64 .x2 = c.a.actions
  time : t.readReg64 .x3 = c.a.now

def teardownCallEvents (c : Call) : List Observation :=
  [(c.base+52,[])]

structure MakehandleSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.makeHandle
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.makeHandleRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = (c.a.input + 8)
  output : t.readReg64 .x2 = c.frame+48

def makeHandleCallEvents (c : Call) : List Observation :=
  [(c.base+108,[])]

structure SendSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.send
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.sendRet
  state : t.readReg64 .x0 = c.a.connection
  request : t.readReg64 .x1 = c.a.actions
  output : t.readReg64 .x2 = c.frame+48

def sendCallEvents (c : Call) : List Observation :=
  [(c.base+136,[])]


end Libp2p.ConnClose.ARM64
