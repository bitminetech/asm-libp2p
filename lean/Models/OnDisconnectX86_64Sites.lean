import Models.OnDisconnectX86_64Entry

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure SearchSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.search
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.searchRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.a.input
  output : t.regs.rdx = c.frame+48

def searchCallEvents (c : Call) : List Observation :=
  [⟨c.base+29,5,none,some ((c.frame-8),8)⟩]

structure OtherSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.other
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.otherRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64
  output : t.regs.rdx = c.frame+80

def otherCallEvents (c : Call) : List Observation :=
  [⟨c.base+135,5,none,some ((c.frame-8),8)⟩]

structure CloseSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.close
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.closeRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+40
  actions : t.regs.rdx = c.a.actions
  time : t.regs.rcx = c.a.now

def closeCallEvents (c : Call) : List Observation :=
  [⟨c.base+181,5,none,some ((c.frame-8),8)⟩]


end Libp2p.OnDisconnect.X86_64
