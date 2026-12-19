import Models.FanoutMaintainARM64Calls

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def plan (c : Call) (t : State) := (Shuffle.ARM64.buffers c.shuffle c.d c.r c.f t)

structure DrawRun (c : Call) (t u : State) : Prop where
  entry : Shuffle.ARM64.Entry c.shuffle c.d c.r c.f t
  link : t.readReg64 .lr = c.base+264
  stack : t.sp = c.frame
  range : (plan c t).rangePtr = c.rangePtr
  data : (plan c t).dataPtr = c.a.list
  drbg : (plan c t).drbg = c.a.drbg
  first : (plan c t).first = 0
  count : (plan c t).count = (pool c.a.q).length
  key : (plan c t).key t.mem = c.a.q.key
  counter : (plan c t).counter t.mem = c.a.q.counter
  ran : Shuffle.ARM64.Run c.shuffle c.d c.r c.f t u

end Libp2p.FanoutMaintain.ARM64
