import Models.ShellPollWindowsARM64Run
namespace Libp2p.ShellPollWindows.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def frame (s : State) := s.sp - 32
def delay (b : Word) := b+220412
def api (b : Word) := b+219872

def privateBytes (s : State) (a : Word) := Contains (frame s) 32 a

def Kept (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def Preserved (s t : State) := Kept s t ∧ t.pc = s.readReg64 .lr ∧
  t.sp = s.sp ∧ t.status = .Running

def countPtr (s : State) := s.readReg64 .x1
def timeoutPtr (s : State) := s.readReg64 (.gpr 2)
def output (s : State) := s.readReg64 (.gpr 3)
def initial (s : State) := request (s.readReg64 .x0) (s.mem.read64 (countPtr s))
  (s.mem.read64 (timeoutPtr s))
def records (op : Request) (a : Word) := Contains op.array (16*op.count.toNat) a
def owned (s : State) (a : Word) :=
  privateBytes s a ∨ changed (initial s) a ∨ Contains (output s) 8 a

structure Boundary (b : Word) (s : State) : Prop where
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 64 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 32 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 16, s.readReg64 .lr ≠ b+word (4*i.val)
  apiCode : s.mem.canExec (api b) 12 = true
  apiAligned : (api b).toNat % 4 = 0
  apiExtent : (api b).toNat + 12 ≤ 2^64
  wellFormed : Input (initial s)
  wordPtr : ∀ p ∈ [countPtr s,timeoutPtr s,output s], p.toNat % 8 = 0 ∧ p.toNat + 8 ≤ 2^64
  sources : ∀ p ∈ [countPtr s,timeoutPtr s], ∀ a, Contains p 8 a → ¬owned s a
  outFree : ∀ a, Contains (output s) 8 a → ¬privateBytes s a ∧ ¬records (initial s) a
  recordFree : ∀ a, records (initial s) a → ¬privateBytes s a
  delayCode : s.mem.canExec (delay b) 12 = true
  delayAligned : (delay b).toNat % 4 = 0
  delayExtent : (delay b).toNat + 12 ≤ 2^64
  countR : s.mem.canRead (countPtr s) 8 = true
  timeoutR : s.mem.canRead (timeoutPtr s) 8 = true
  outW : s.mem.canWrite (output s) 8 = true
  arrayR : s.mem.canRead (initial s).array (16*(initial s).count.toNat) = true
  arrayW : s.mem.canWrite (initial s).array (16*(initial s).count.toNat) = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, owned s a → ¬Contains b 64 a ∧ ¬Contains (s.readReg64 .lr) 4 a ∧
    ¬Contains (api b) 12 a ∧ ¬Contains (delay b) 12 a

structure Ready (b : Word) (s u : State) (op : Request) : Prop where
  pc : u.pc = api b
  live : u.status = .Running
  executable : u.mem.canExec u.pc 12 = true
  stack : u.sp.toNat % 16 = 0
  array : u.readReg64 .x0 = op.array
  count : u.readReg64 .x1 = op.count
  timeout : u.readReg64 (.gpr 2) = op.timeout
  valid : Input op
  readable : u.mem.canRead op.array (16*op.count.toNat) = true
  writable : u.mem.canWrite op.array (16*op.count.toNat) = true
  descriptors : ∀ a, records op a → u.mem.cells a = s.mem.cells a
  resume : u.readReg64 .lr = b+24

structure DelayReady (b : Word) (u : State) (ms : Word) : Prop where
  pc : u.pc = delay b
  live : u.status = .Running
  executable : u.mem.canExec u.pc 12 = true
  stack : u.sp.toNat % 16 = 0
  duration : u.readReg64 .x0 = ms
  resume : u.readReg64 .lr = b+36

structure Native (u v : State) (writesAt : Word → Prop) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  changes : ∀ a, ¬writesAt a → v.mem.cells a = u.mem.cells a
  perms : ∀ a, v.mem.perm a = u.mem.perm a
  reads : ∀ a n, u.mem.canRead a n = true → v.mem.canRead a n = true
  writes : ∀ a n, v.mem.canWrite a n = u.mem.canWrite a n

structure Reply (u v : State) (op : Request) (rc : BitVec 32) : Prop extends
    Native u v (changed op) where
  outcome : (v.readReg64 .x0).setWidth 32 = rc
  valid : Answer op rc v.mem.read64

def before (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),(b+8,[.read (timeoutPtr s) 8]),
   (b+12,[.write (frame s+16) 8,.write (frame s+24) 8]),(b+16,[.read (countPtr s) 8]),(b+20,[])]

def fallback (b : Word) (s : State) : List Observation :=
  [(b+24,[]),(b+28,[.read (frame s+16) 8]),(b+32,[])]

def after (b : Word) (s : State) (waited : Bool) : List Observation :=
  [(if waited then b+36 else b+24,[]),(b+40,[]),(b+44,[.read (frame s+24) 8]),
   (b+48,[.write (output s) 8]),(b+52,[]),(b+56,[.read (frame s) 8,.read (frame s+8) 8]),(b+60,[])]

end Libp2p.ShellPollWindows.ARM64
