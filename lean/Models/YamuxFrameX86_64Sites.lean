import Models.YamuxFrameX86_64Entry

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure ChooseSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.choose
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.chooseRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64
  output : t.regs.rdx = c.frame+88

def chooseCallEvents (c : Call) : List Observation :=
  [⟨c.base+368,5,none,some ((c.frame-8),8)⟩]

structure SlotIndexSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.slotIndex
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.slotIndexRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+88
  output : t.regs.rdx = c.frame+96

def slotIndexCallEvents (c : Call) : List Observation :=
  [⟨c.base+433,5,none,some ((c.frame-8),8)⟩]

structure FinishFrameSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.finishFrame
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.finishFrameRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+64
  actions : t.regs.rdx = c.a.actions

def finishFrameCallEvents (c : Call) : List Observation :=
  [⟨c.base+992,5,none,some ((c.frame-8),8)⟩]

structure FailSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.fail
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.failRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.a.input
  actions : t.regs.rdx = c.a.actions
  time : t.regs.rcx = c.a.now

def failCallEvents (c : Call) : List Observation :=
  [⟨c.base+1249,5,none,some ((c.frame-8),8)⟩]


end Libp2p.YamuxFrame.X86_64
