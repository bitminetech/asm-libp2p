import Models.ConnTeardownX86_64Packet

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure KillSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.kill
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.killRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64
  actions : t.regs.rdx = c.a.actions

def killCallEvents (c : Call) : List Observation :=
  [⟨c.base+462,5,none,some ((c.frame-8),8)⟩]

structure SearchSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.search
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.searchRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64
  output : t.regs.rdx = c.frame+80

def searchCallEvents (c : Call) : List Observation :=
  [⟨c.base+585,5,none,some ((c.frame-8),8)⟩]

structure RestartSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.restart
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.restartRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64

def restartCallEvents (c : Call) : List Observation :=
  [⟨c.base+705,5,none,some ((c.frame-8),8)⟩]

structure DepartSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.depart
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.departRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64
  actions : t.regs.rdx = c.a.actions

def departCallEvents (c : Call) : List Observation :=
  [⟨c.base+805,5,none,some ((c.frame-8),8)⟩]

structure ReserveSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.reserve
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.reserveRet
  state : t.regs.rdi = c.a.actions
  request : t.regs.rsi = c.frame+64

def reserveCallEvents (c : Call) : List Observation :=
  [⟨c.base+893,5,none,some ((c.frame-8),8)⟩]

structure ReleaseSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.release
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.releaseRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64

def releaseCallEvents (c : Call) : List Observation :=
  [⟨c.base+987,5,none,some ((c.frame-8),8)⟩]


end Libp2p.ConnTeardown.X86_64
