import Models.OnDisconnectARM64Entry

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure SearchSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.search
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.searchRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.a.input
  output : t.readReg64 .x2 = c.frame+48

def searchCallEvents (c : Call) : List Observation :=
  [(c.base+28,[])]

structure OtherSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.other
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.otherRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64
  output : t.readReg64 .x2 = c.frame+80

def otherCallEvents (c : Call) : List Observation :=
  [(c.base+116,[])]

structure CloseSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.close
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.closeRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+40
  actions : t.readReg64 .x2 = c.a.actions
  time : t.readReg64 .x3 = c.a.now

def closeCallEvents (c : Call) : List Observation :=
  [(c.base+156,[])]


end Libp2p.OnDisconnect.ARM64
