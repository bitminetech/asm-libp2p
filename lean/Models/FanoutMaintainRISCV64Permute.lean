import Models.FanoutMaintainRISCV64Calls
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def plan (c : Call) (t : Machine) := (Shuffle.RISCV64.buffers c.shuffle c.d c.r c.f (c.cpu t))

structure DrawRun (c : Call) (t u : Machine) : Prop where
  entry : Shuffle.RISCV64.Entry c.shuffle c.d c.r c.f (c.cpu t) t
  link : (c.cpu t).reg 1 = c.base+300
  stack : (c.cpu t).reg 2 = c.frame
  range : (plan c t).rangePtr = c.rangePtr
  data : (plan c t).dataPtr = c.a.list
  drbg : (plan c t).drbg = c.a.drbg
  first : (plan c t).first = 0
  count : (plan c t).count = (pool c.a.q).length
  key : (plan c t).key (c.cpu t).mem = c.a.q.key
  counter : (plan c t).counter (c.cpu t).mem = c.a.q.counter
  ran : ∃ v, Shuffle.RISCV64.Run c.shuffle c.d c.r c.f (c.cpu t) t v u

end Libp2p.FanoutMaintain.RISCV64
