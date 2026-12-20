import Models.RpcSubX86_64Entry

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure NextFieldSite (c : Call) (x : Word) (t : Cpu) : Prop where
  pc : t.rip = c.nextField
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.nextFieldRet
  state : t.regs.rdi = x
  request : t.regs.rsi = c.frame+144

def nextFieldCallEvents (c : Call) : List Observation :=
  [⟨c.base+170,5,none,some ((c.frame-8),8)⟩]

structure DigestSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.digest
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.digestRet
  state : t.regs.rdi = c.frame+208
  request : t.regs.rsi = c.frame+192
  output : t.regs.rdx = c.frame+200

def digestCallEvents (c : Call) : List Observation :=
  [⟨c.base+516,5,none,some ((c.frame-8),8)⟩]

structure FindSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.find
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.findRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+192
  output : t.regs.rdx = c.frame+464

def findCallEvents (c : Call) : List Observation :=
  [⟨c.base+542,5,none,some ((c.frame-8),8)⟩]

structure NotifySite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.notify
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.notifyRet
  state : t.regs.rdi = c.a.actions
  request : t.regs.rsi = c.frame+176
  output : t.regs.rdx = c.frame+48

def notifyCallEvents (c : Call) : List Observation :=
  [⟨c.base+774,5,none,some ((c.frame-8),8)⟩]

structure RemoveSite (c : Call) (x y : Word) (t : Cpu) : Prop where
  pc : t.rip = c.remove
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.removeRet
  state : t.regs.rdi = x
  request : t.regs.rsi = y
  output : t.regs.rdx = c.a.now
  time : t.regs.rcx = c.a.state+920

def removeCallEvents (c : Call) : List Observation :=
  [⟨c.base+1046,5,none,some ((c.frame-8),8)⟩]


end Libp2p.RpcSub.X86_64
