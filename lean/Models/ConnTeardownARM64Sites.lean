import Models.ConnTeardownARM64Packet

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure KillSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.kill
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.killRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64
  actions : t.readReg64 .x2 = c.a.actions

def killCallEvents (c : Call) : List Observation :=
  [(c.base+352,[])]

structure SearchSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.search
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.searchRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64
  output : t.readReg64 .x2 = c.frame+80

def searchCallEvents (c : Call) : List Observation :=
  [(c.base+452,[])]

structure RestartSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.restart
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.restartRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64

def restartCallEvents (c : Call) : List Observation :=
  [(c.base+572,[])]

structure DepartSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.depart
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.departRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64
  actions : t.readReg64 .x2 = c.a.actions

def departCallEvents (c : Call) : List Observation :=
  [(c.base+652,[])]

structure ReserveSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.reserve
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.reserveRet
  state : t.readReg64 .x0 = c.a.actions
  request : t.readReg64 .x1 = c.frame+64

def reserveCallEvents (c : Call) : List Observation :=
  [(c.base+728,[])]

structure ReleaseSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.release
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.releaseRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+64

def releaseCallEvents (c : Call) : List Observation :=
  [(c.base+816,[])]


end Libp2p.ConnTeardown.ARM64
