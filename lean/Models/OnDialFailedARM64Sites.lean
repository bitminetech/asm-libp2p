import Models.OnDialFailedARM64Entry

namespace Libp2p.OnDialFailed.ARM64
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
  [(c.base+24,[])]

structure TeardownSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.teardown
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.teardownRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+40
  actions : t.readReg64 .x2 = c.a.actions
  time : t.readReg64 .x3 = c.a.now

def teardownCallEvents (c : Call) : List Observation :=
  [(c.base+108,[])]

structure ReleaseSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.release
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.releaseRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+48

def releaseCallEvents (c : Call) : List Observation :=
  [(c.base+120,[])]


end Libp2p.OnDialFailed.ARM64
