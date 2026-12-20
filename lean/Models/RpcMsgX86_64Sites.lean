import Models.RpcMsgX86_64Entry

namespace Libp2p.RpcMsg.X86_64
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
  [⟨c.base+175,5,none,some ((c.frame-8),8)⟩]

structure DigestSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.digest
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.digestRet
  state : t.regs.rdi = c.frame+208
  request : t.regs.rsi = c.frame+192
  output : t.regs.rdx = c.frame+200

def digestCallEvents (c : Call) : List Observation :=
  [⟨c.base+489,5,none,some ((c.frame-8),8)⟩]

structure FindSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.find
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.findRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+192
  output : t.regs.rdx = c.frame+464

def findCallEvents (c : Call) : List Observation :=
  [⟨c.base+515,5,none,some ((c.frame-8),8)⟩]

structure InvalidSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.invalid
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.invalidRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+96

def invalidCallEvents (c : Call) : List Observation :=
  [⟨c.base+656,5,none,some ((c.frame-8),8)⟩]

structure AllocSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.alloc
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.allocRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+80
  output : t.regs.rdx = c.frame+472

def allocCallEvents (c : Call) : List Observation :=
  [⟨c.base+854,5,none,some ((c.frame-8),8)⟩]


end Libp2p.RpcMsg.X86_64
