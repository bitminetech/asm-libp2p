import Models.FanoutMaintainX86_64Permute

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

def saved (s : Cpu) := (s.regs.rbx,s.regs.rbp,s.regs.r12,s.regs.r13,s.regs.r14,s.regs.r15,
  s.fsBase,s.gsBase,s.xmm,s.mxcsr,s.mmx)

def ABI (s t : Cpu) := t.rip = ret s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ saved t = saved s

end Libp2p.FanoutMaintain.X86_64
