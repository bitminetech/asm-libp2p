import Models.ShellWsaStartARM64Run
namespace Libp2p.ShellWsaStart.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def frame (s : State) := s.sp - 32
def data (s : State) := frame s - 416
def field (s : State) := s.readReg64 .x0 + 72
def api (b : Word) := b+220412

def privateBytes (s : State) (a : Word) := Contains (frame s) 32 a ∨ Contains (data s) 408 a
def owned (s : State) (a : Word) := privateBytes s a ∨ Contains (field s) 8 a

def Kept (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def Preserved (s t : State) := Kept s t ∧ t.pc = s.readReg64 .lr ∧
  t.sp = s.sp ∧ t.status = .Running

structure Boundary (b : Word) (s : State) : Prop where
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 72 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 448 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 18, s.readReg64 .lr ≠ b+word (4*i.val)
  apiCode : s.mem.canExec (api b) 12 = true
  apiAligned : (api b).toNat % 4 = 0
  apiExtent : (api b).toNat + 12 ≤ 2^64
  context : (s.readReg64 .x0).toNat + 80 ≤ 2^64
  aligned : (s.readReg64 .x0).toNat % 8 = 0
  fresh : s.mem.read64 (field s) = 0
  fieldW : s.mem.canWrite (field s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  output : s.mem.canWrite (data s) 408 = true
  separate : ∀ a, owned s a → ¬Contains b 72 a ∧ ¬Contains (s.readReg64 .lr) 4 a ∧ ¬Contains (api b) 12 a
  independent : ∀ a, privateBytes s a → ¬Contains (s.readReg64 .x0) 80 a

structure Ready (b : Word) (u : State) (op : Startup) : Prop where
  pc : u.pc = api b
  live : u.status = .Running
  executable : u.mem.canExec u.pc 12 = true
  version : (u.readReg64 .x0).setWidth 16 = op.version
  argument : u.readReg64 .x1 = op.data
  stack : u.sp.toNat % 16 = 0
  extent : u.sp.toNat + 408 ≤ 2^64
  layout : op.data = u.sp
  size : op.bytes = 408
  writable : u.mem.canWrite op.data op.bytes = true
  resume : u.readReg64 .lr = b+32

structure Reply (u v : State) (rc : BitVec 32) (refs refs' : Nat) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  outcome : (v.readReg64 .x0).setWidth 32 = rc
  changes : ∀ a, ¬Contains (u.readReg64 .x1) 408 a → v.mem.cells a = u.mem.cells a
  perms : ∀ a, v.mem.perm a = u.mem.perm a
  reads : ∀ a n, u.mem.canRead a n = true → v.mem.canRead a n = true
  writes : ∀ a n, v.mem.canWrite a n = u.mem.canWrite a n
  acquired : refs' = if rc = 0 then refs+1 else refs

def before (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[]),(b+16,[]),(b+20,[]),(b+24,[]),(b+28,[])]

def after (b : Word) (s : State) (rc : BitVec 32) : List Observation :=
  [(b+32,[]),(b+36,[])] ++
  (if rc = 0 then [(b+40,[]),(b+44,[.write (field s) 8]),(b+48,[])] else []) ++
  [(b+52,[]),(b+56,[]),(b+60,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+64,[.read (frame s) 8,.read (frame s+8) 8]),(b+68,[])]

end Libp2p.ShellWsaStart.ARM64
