import Models.QDialFailedX86_64Entry

namespace Libp2p.QDialFailed.X86_64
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

structure ReasonSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.reason
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.reasonRet
  state : t.regs.rdi = (c.a.input + 8)
  request : t.regs.rsi = c.frame+40

def reasonCallEvents (c : Call) : List Observation :=
  [⟨c.base+97,5,none,some ((c.frame-8),8)⟩]

structure TeardownSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.teardown
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.teardownRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+40
  actions : t.regs.rdx = c.a.actions
  time : t.regs.rcx = c.a.now

def teardownCallEvents (c : Call) : List Observation :=
  [⟨c.base+122,5,none,some ((c.frame-8),8)⟩]

structure ReleaseSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.release
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.releaseRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+48

def releaseCallEvents (c : Call) : List Observation :=
  [⟨c.base+137,5,none,some ((c.frame-8),8)⟩]


end Libp2p.QDialFailed.X86_64
