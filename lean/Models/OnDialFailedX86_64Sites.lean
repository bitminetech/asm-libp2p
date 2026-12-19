import Models.OnDialFailedX86_64Entry

namespace Libp2p.OnDialFailed.X86_64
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
  [⟨c.base+24,5,none,some ((c.frame-8),8)⟩]

structure TeardownSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.teardown
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.teardownRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+40
  actions : t.regs.rdx = c.a.actions
  time : t.regs.rcx = c.a.now

def teardownCallEvents (c : Call) : List Observation :=
  [⟨c.base+111,5,none,some ((c.frame-8),8)⟩]

structure ReleaseSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.release
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.releaseRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+48

def releaseCallEvents (c : Call) : List Observation :=
  [⟨c.base+126,5,none,some ((c.frame-8),8)⟩]


end Libp2p.OnDialFailed.X86_64
