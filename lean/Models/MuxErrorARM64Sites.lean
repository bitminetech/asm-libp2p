import Models.MuxErrorARM64Entry

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure CloseSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.close
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.closeRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+16
  actions : t.readReg64 .x2 = c.a.actions
  time : t.readReg64 .x3 = c.a.now

def closeCallEvents (c : Call) : List Observation :=
  [(c.base+28,[])]


end Libp2p.MuxError.ARM64
