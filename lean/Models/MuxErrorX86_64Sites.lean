import Models.MuxErrorX86_64Entry

namespace Libp2p.MuxError.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure CloseSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.close
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.closeRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+16
  actions : t.regs.rdx = c.a.actions
  time : t.regs.rcx = c.a.now

def closeCallEvents (c : Call) : List Observation :=
  [⟨c.base+29,5,none,some ((c.frame-8),8)⟩]


end Libp2p.MuxError.X86_64
