import Models.FanoutMaintainX86_64Calls

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

def plan (c : Call) (t : Cpu) := (Shuffle.X86_64.buffers c.shuffle c.d c.r c.f t)

structure DrawRun (c : Call) (t u : Cpu) : Prop where
  entry : Shuffle.X86_64.Entry c.shuffle c.d c.r c.f t
  link : ret t = c.base+317
  stack : t.regs.rsp = c.frame-8
  range : (plan c t).rangePtr = c.rangePtr
  data : (plan c t).dataPtr = c.a.list
  drbg : (plan c t).drbg = c.a.drbg
  first : (plan c t).first = 0
  count : (plan c t).count = (pool c.a.q).length
  key : (plan c t).key (byteView t.mem) = c.a.q.key
  counter : (plan c t).counter (byteView t.mem) = c.a.q.counter
  ran : Shuffle.X86_64.Run c.shuffle c.d c.r c.f t u

end Libp2p.FanoutMaintain.X86_64
