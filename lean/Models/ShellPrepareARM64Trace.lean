import Models.ShellPrepareARM64Contract

namespace Libp2p.ShellPrepare.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access)

def beginCall (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+4,[]),
   (b+8,[]),
   (b+12,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+16,[]),
   (b+20,[]),
   (b+24,[]),
   (b+28,[])]

def checkFirst (b : Word) (s : State) : List Observation :=
  [(b+32,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+36,[.read (output s) 8]),
   (b+40,[])]

def more (b : Word) (_s : State) : List Observation :=
  [(b+44,[]),
   (b+48,[]),
   (b+52,[])]

def checkSecond (b : Word) (s : State) : List Observation :=
  [(b+56,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+60,[.read (output s) 8]),
   (b+64,[])]

def sendOption (b : Word) (s : State) : List Observation :=
  [(b+68,[]),
   (b+72,[.read (requestPtr s) 8]),
   (b+76,[]),
   (b+80,[]),
   (b+84,[]),
   (b+88,[])]

def store (b : Word) (s : State) : List Observation :=
  [(b+92,[]),
   (b+96,[.read (frame s+8) 8]),
   (b+100,[.write (output s) 8])]

def exitTrace (b : Word) (s : State) : List Observation :=
  [(b+104,[]),
   (b+108,[]),
   (b+112,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+116,[])]

def leading (b : Word) (s : State) (first : Bool) :=
  if first then beginCall b s else checkFirst b s ++ more b s

def suffix (b : Word) (s : State) (stage : Stage) :=
  (match stage with
   | .nonblock => checkFirst b s
   | .cloexec => checkSecond b s
   | .noSigpipe => store b s) ++ exitTrace b s

def incoming (b : Word) (s : State) := checkSecond b s ++ sendOption b s

def childBefore (b : Word) (s : State) (first : Bool) : List Observation :=
  [(b,[.write ((frame s-32)+16) 8,.write ((frame s-32)+24) 8]),(b+4,[]),(b+8,[]),
   (b+12,[.read (value s first) 8]),(b+16,[.write ((frame s-32)) 8,.write ((frame s-32)+8) 8]),
   (b+20,[.read (requestPtr s) 8]),(b+24,[.read (command s first) 8]),(b+28,[])]

def childAfter (b : Word) (s : State) : List Observation :=
  [(b+32,[]),(b+36,[.read ((frame s-32)+8) 8]),(b+40,[.write (output s) 8]),
   (b+44,[]),(b+48,[]),(b+52,[.read ((frame s-32)+16) 8,.read ((frame s-32)+24) 8]),(b+56,[])]

structure Ready (b : Word) (u : State) (socket : Word) (ptr : Word) : Prop where
  pc : u.pc = api b
  running : u.status = .Running
  stack : u.sp.toNat % 16 = 0
  execute : u.mem.canExec u.pc 4 = true
  arg : u.readReg64 .x0 = socket
  level : u.readReg64 .x1 = 65535
  name : u.readReg64 (.gpr 2) = 4130
  address : u.readReg64 (.gpr 3) = ptr+32
  size : u.readReg64 (.gpr 4) = 4
  one : u.mem.read64 (ptr+32) = 1
  read : u.mem.canRead (ptr+32) 4 = true
  resume : u.readReg64 .lr = b+92

structure Reply (u v : State) (rc err : Code) (old now : Bool) (last : Option Code) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  kept : Kept u v
  memory : v.mem = u.mem
  result : (v.readReg64 .x0).setWidth 32 = rc
  code : rc = 0 ∨ rc = 0xffffffff
  setting : now = if rc = 0 then true else old
  error : last = if rc = 0 then none else some err

end Libp2p.ShellPrepare.ARM64
