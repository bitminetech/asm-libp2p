import Models.ShellPrepareX86_64Contract

namespace Libp2p.ShellPrepare.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)

def beginCall (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,4,none,some (frame s,8)⟩,
   ⟨b+8,5,none,some (frame s+8,8)⟩,
   ⟨b+13,3,none,none⟩,
   ⟨b+16,4,none,none⟩,
   ⟨b+20,4,none,none⟩,
   ⟨b+24,5,none,some (link s,8)⟩]

def checkFirst (b : Word) (s : Cpu) : List Observation :=
  [⟨b+29,4,some (frame s,8),none⟩,
   ⟨b+33,5,some (frame s+8,8),none⟩,
   ⟨b+38,3,some (output s,8),none⟩,
   ⟨b+41,3,none,none⟩,
   ⟨b+44,2,none,none⟩]

def more (b : Word) (s : Cpu) : List Observation :=
  [⟨b+46,4,none,none⟩,
   ⟨b+50,4,none,none⟩,
   ⟨b+54,5,none,some (link s,8)⟩]

def checkSecond (b : Word) (s : Cpu) : List Observation :=
  [⟨b+59,4,some (frame s,8),none⟩,
   ⟨b+63,5,some (frame s+8,8),none⟩,
   ⟨b+68,3,some (output s,8),none⟩,
   ⟨b+71,3,none,none⟩,
   ⟨b+74,2,none,none⟩]

def sendOption (b : Word) (s : Cpu) : List Observation :=
  [⟨b+76,4,none,none⟩,
   ⟨b+80,3,some (requestPtr s,8),none⟩,
   ⟨b+83,5,none,none⟩,
   ⟨b+88,5,none,none⟩,
   ⟨b+93,6,none,none⟩,
   ⟨b+99,5,none,some (link s,8)⟩]

def store (b : Word) (s : Cpu) : List Observation :=
  [⟨b+104,2,none,none⟩,
   ⟨b+106,5,some (frame s+8,8),none⟩,
   ⟨b+111,3,none,some (output s,8)⟩]

def exitTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+114,2,none,none⟩,
   ⟨b+116,4,none,none⟩,
   ⟨b+120,1,some (s.regs.rsp,8),none⟩]

def leading (b : Word) (s : Cpu) (first : Bool) :=
  if first then beginCall b s else checkFirst b s ++ more b s

def suffix (b : Word) (s : Cpu) (stage : Stage) :=
  (match stage with
   | .nonblock => checkFirst b s
   | .cloexec => checkSecond b s
   | .noSigpipe => store b s) ++ exitTrace b s

def incoming (b : Word) (s : Cpu) := checkSecond b s ++ sendOption b s

def childBefore (b : Val) (s : Cpu) (first : Bool) : List Observation :=
  [⟨b,4,none,none⟩, ⟨b+4,4,none,some ((link s-8),8)⟩, ⟨b+8,3,some (requestPtr s,8),none⟩,
   ⟨b+11,3,some (command s first,8),none⟩, ⟨b+14,3,some (value s first,8),none⟩,
   ⟨b+17,2,none,none⟩, ⟨b+19,5,none,some (link s-8-8,8)⟩]

def childAfter (b : Val) (s : Cpu) : List Observation :=
  [⟨b+24,2,none,none⟩,⟨b+26,4,some ((link s-8),8),none⟩,
   ⟨b+30,3,none,some (output s,8)⟩,⟨b+33,2,none,none⟩,
   ⟨b+35,4,none,none⟩,⟨b+39,1,some (link s,8),none⟩]

structure Ready (r : Rights) (b : Word) (u : Cpu) (socket : Word) (ptr : Word) : Prop where
  pc : u.rip = api b
  running : u.ms = none
  stack : u.regs.rsp.toNat % 16 = 8
  execute : r.execute u.rip 5
  arg : u.regs.rdi = socket
  level : u.regs.rsi = 65535
  name : u.regs.rdx = 4130
  address : u.regs.rcx = ptr+32
  size : u.regs.r8 = 4
  one : u.mem.readSize .q (ptr+32) = 1
  read : r.read (ptr+32) 4
  link : r.read u.regs.rsp 8
  resume : ret u = b+104

structure Reply (u v : Cpu) (rc err : Code) (old now : Bool) (last : Option Code) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  kept : Kept u v
  memory : v.mem = u.mem
  result : v.regs.rax.setWidth 32 = rc
  code : rc = 0 ∨ rc = 0xffffffff
  setting : now = if rc = 0 then true else old
  error : last = if rc = 0 then none else some err

end Libp2p.ShellPrepare.X86_64
