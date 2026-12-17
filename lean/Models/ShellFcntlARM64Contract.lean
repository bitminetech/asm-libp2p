import Models.ShellFcntlARM64Run
namespace Libp2p.ShellFcntl.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def frame (s : State) := s.sp - 32
def socketPtr (s : State) := s.readReg64 .x0
def api (b : Word) := b+60

def privateBytes (s : State) (a : Word) := Contains (frame s) 32 a

def Kept (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def Preserved (s t : State) := Kept s t ∧ t.pc = s.readReg64 .lr ∧
  t.sp = s.sp ∧ t.status = .Running

def commandPtr (s : State) := s.readReg64 .x1
def valuePtr (s : State) := s.readReg64 (.gpr 2)
def output (s : State) := s.readReg64 (.gpr 3)
def initial (s : State) := request (s.mem.read64 (socketPtr s))
  (s.mem.read64 (commandPtr s)) (s.mem.read64 (valuePtr s))
def owned (s : State) (a : Word) := privateBytes s a ∨ Contains (output s) 8 a

structure Boundary (b : Word) (s : State) : Prop where
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 64 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 32 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 15, s.readReg64 .lr ≠ b+word (4*i.val)
  apiCode : s.mem.canExec (api b) 4 = true
  apiAligned : (api b).toNat % 4 = 0
  apiExtent : (api b).toNat + 4 ≤ 2^64
  command : Setter (initial s)
  wordPtr : ∀ p ∈ [socketPtr s,commandPtr s,valuePtr s,output s], p.toNat % 8 = 0 ∧ p.toNat + 8 ≤ 2^64
  sources : ∀ p ∈ [socketPtr s,commandPtr s,valuePtr s], ∀ a, Contains p 8 a → ¬owned s a
  outFree : ∀ a, Contains (output s) 8 a → ¬privateBytes s a
  socketR : s.mem.canRead (socketPtr s) 8 = true
  commandR : s.mem.canRead (commandPtr s) 8 = true
  valueR : s.mem.canRead (valuePtr s) 8 = true
  outW : s.mem.canWrite (output s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, owned s a → ¬Contains b 60 a ∧ ¬Contains (s.readReg64 .lr) 4 a ∧ ¬Contains (api b) 4 a

structure Ready (b : Word) (u : State) (op : Request) : Prop where
  pc : u.pc = api b
  live : u.status = .Running
  executable : u.mem.canExec u.pc 4 = true
  stack : u.sp.toNat % 16 = 0
  descriptor : u.readReg64 .x0 = op.descriptor
  command : u.readReg64 .x1 = op.command
  variadic : u.mem.read64 u.sp = op.value
  readable : u.mem.canRead u.sp 8 = true
  writable : u.mem.canWrite u.sp 8 = true
  valid : Setter op
  resume : u.readReg64 .lr = b+32

structure Reply (u v : State) (rc err : BitVec 32) (op : Request) (prior mode : ShellFcntl.Flags) (last : Option (BitVec 32)) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  outcome : (v.readReg64 .x0).setWidth 32 = rc
  changes : ∀ a, ¬Contains u.sp 8 a → v.mem.cells a = u.mem.cells a
  perms : ∀ a, v.mem.perm a = u.mem.perm a
  reads : ∀ a n, u.mem.canRead a n = true → v.mem.canRead a n = true
  writes : ∀ a n, v.mem.canWrite a n = u.mem.canWrite a n
  code : rc = 0 ∨ rc = 0xffffffff
  setting : mode = if rc = 0 then
    (if op.command = 4 then {prior with nonblock := true} else {prior with closeOnExec := true}) else prior
  error : last = if rc = 0 then none else some err

def before (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s+16) 8,.write (frame s+24) 8]),(b+4,[]),(b+8,[]),
   (b+12,[.read (valuePtr s) 8]),(b+16,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+20,[.read (socketPtr s) 8]),(b+24,[.read (commandPtr s) 8]),(b+28,[])]

def after (b : Word) (s : State) : List Observation :=
  [(b+32,[]),(b+36,[.read (frame s+8) 8]),(b+40,[.write (output s) 8]),
   (b+44,[]),(b+48,[]),(b+52,[.read (frame s+16) 8,.read (frame s+24) 8]),(b+56,[])]

end Libp2p.ShellFcntl.ARM64
