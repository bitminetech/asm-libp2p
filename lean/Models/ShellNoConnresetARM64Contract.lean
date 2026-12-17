import Models.ShellNoConnresetARM64Run
namespace Libp2p.ShellNoConnreset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def frame (s : State) := s.sp - 32
def field (s : State) := s.readReg64 .x0
def api (b : Word) := b+219764

def privateBytes (s : State) (a : Word) := Contains (frame s) 32 a

def Kept (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def Preserved (s t : State) := Kept s t ∧ t.pc = s.readReg64 .lr ∧
  t.sp = s.sp ∧ t.status = .Running

def initial (s : State) := s.mem.read64 (field s)

structure Boundary (b : Word) (s : State) : Prop where
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 80 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 32 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 20, s.readReg64 .lr ≠ b+word (4*i.val)
  apiCode : s.mem.canExec (api b) 12 = true
  apiAligned : (api b).toNat % 4 = 0
  apiExtent : (api b).toNat + 12 ≤ 2^64
  context : (s.readReg64 .x0).toNat + 8 ≤ 2^64
  aligned : (s.readReg64 .x0).toNat % 8 = 0
  fieldR : s.mem.canRead (field s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, privateBytes s a → ¬Contains b 80 a ∧ ¬Contains (s.readReg64 .lr) 4 a ∧ ¬Contains (api b) 12 a
  independent : ∀ a, privateBytes s a → ¬Contains (s.readReg64 .x0) 8 a

structure Ready (b : Word) (u : State) (op : Request) : Prop where
  pc : u.pc = api b
  live : u.status = .Running
  executable : u.mem.canExec u.pc 12 = true
  stack : u.sp.toNat % 16 = 0
  socket : u.readReg64 .x0 = op.socket
  command : u.readReg64 .x1 = op.command
  argument : u.readReg64 (.gpr 2) = u.sp+8
  length : u.readReg64 (.gpr 3) = 4
  noOutput : u.readReg64 (.gpr 4) = 0 ∧ u.readReg64 (.gpr 5) = 0
  count : u.readReg64 (.gpr 6) = u.sp+12
  synchronous : u.readReg64 (.gpr 7) = 0
  noCallback : u.mem.read64 u.sp = 0
  ninthRead : u.mem.canRead u.sp 8 = true
  value : u.mem.read64 (u.readReg64 (.gpr 2)) = op.mode
  readable : u.mem.canRead (u.readReg64 (.gpr 2)) 8 = true
  writable : u.mem.canWrite (u.readReg64 (.gpr 2)) 8 = true
  resume : u.readReg64 .lr = b+56

structure Reply (u v : State) (rc err : BitVec 32) (prior mode : Bool) (last : Option (BitVec 32)) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  outcome : (v.readReg64 .x0).setWidth 32 = rc
  changes : ∀ a, ¬Contains (u.readReg64 (.gpr 2)) 8 a → v.mem.cells a = u.mem.cells a
  perms : ∀ a, v.mem.perm a = u.mem.perm a
  reads : ∀ a n, u.mem.canRead a n = true → v.mem.canRead a n = true
  writes : ∀ a n, v.mem.canWrite a n = u.mem.canWrite a n
  setting : mode = if rc = 0 then false else prior
  error : last = if rc = 0 then none else some err

def before (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s+16) 8,.write (frame s+24) 8]),(b+4,[]),(b+8,[]),
   (b+12,[.write (frame s) 8,.write (frame s+8) 8]),(b+16,[.read (field s) 8]),
   (b+20,[]),(b+24,[]),(b+28,[]),(b+32,[]),(b+36,[]),(b+40,[]),(b+44,[]),(b+48,[]),(b+52,[])]

def after (b : Word) (s : State) (_rc : BitVec 32) : List Observation :=
  [(b+56,[]),(b+60,[]),(b+64,[]),(b+68,[]),
   (b+72,[.read (frame s+16) 8,.read (frame s+24) 8]),(b+76,[])]

end Libp2p.ShellNoConnreset.ARM64
