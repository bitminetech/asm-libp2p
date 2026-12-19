import Models.ConnCloseX86_64Entry

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure TeardownSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.teardown
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.teardownRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.a.input
  actions : t.regs.rdx = c.a.actions
  time : t.regs.rcx = c.a.now

def teardownCallEvents (c : Call) : List Observation :=
  [⟨c.base+48,5,none,some ((c.frame-8),8)⟩]

structure MakehandleSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.makeHandle
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.makeHandleRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = (c.a.input + 8)
  output : t.regs.rdx = c.frame+48

def makeHandleCallEvents (c : Call) : List Observation :=
  [⟨c.base+106,5,none,some ((c.frame-8),8)⟩]

structure SendSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.send
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.sendRet
  state : t.regs.rdi = c.a.connection
  request : t.regs.rsi = c.a.actions
  output : t.regs.rdx = c.frame+48

def sendCallEvents (c : Call) : List Observation :=
  [⟨c.base+138,5,none,some ((c.frame-8),8)⟩]


end Libp2p.ConnClose.X86_64
