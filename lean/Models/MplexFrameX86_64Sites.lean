import Models.MplexFrameX86_64Entry

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure FindSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.find
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.findRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64
  output : t.regs.rdx = c.frame+88

def findCallEvents (c : Call) : List Observation :=
  [⟨c.base+181,5,none,some ((c.frame-8),8)⟩]

structure CreateSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.create
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.createRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64
  output : t.regs.rdx = c.frame+88

def createCallEvents (c : Call) : List Observation :=
  [⟨c.base+245,5,none,some ((c.frame-8),8)⟩]

structure ResetSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.reset
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.resetRet
  state : t.regs.rdi = c.a.connection+1632
  request : t.regs.rsi = c.frame+64

def resetCallEvents (c : Call) : List Observation :=
  [⟨c.base+318,5,none,some ((c.frame-8),8)⟩]

structure SlotIndexSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.slotIndex
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.slotIndexRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+88
  output : t.regs.rdx = c.frame+96

def slotIndexCallEvents (c : Call) : List Observation :=
  [⟨c.base+353,5,none,some ((c.frame-8),8)⟩]

structure FinishFrameSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.finishFrame
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.finishFrameRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64
  actions : t.regs.rdx = c.a.actions

def finishFrameCallEvents (c : Call) : List Observation :=
  [⟨c.base+935,5,none,some ((c.frame-8),8)⟩]

structure FailSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.fail
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.failRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.a.input
  actions : t.regs.rdx = c.a.actions
  time : t.regs.rcx = c.a.now

def failCallEvents (c : Call) : List Observation :=
  [⟨c.base+962,5,none,some ((c.frame-8),8)⟩]


end Libp2p.MplexFrame.X86_64
