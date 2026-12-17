import Models.ShellWsaEndARM64Run
namespace Libp2p.ShellWsaEnd.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def frame (s : State) := s.sp - 32
def field (s : State) := s.readReg64 .x0 + 72
def api (b : Word) := b+220284

def privateBytes (s : State) (a : Word) := Contains (frame s) 32 a
def owned (s : State) (a : Word) := privateBytes s a ∨ Contains (field s) 8 a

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
  codeExtent : b.toNat + 60 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 32 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 15, s.readReg64 .lr ≠ b+word (4*i.val)
  apiCode : s.mem.canExec (api b) 12 = true
  apiAligned : (api b).toNat % 4 = 0
  apiExtent : (api b).toNat + 12 ≤ 2^64
  context : (s.readReg64 .x0).toNat + 80 ≤ 2^64
  aligned : (s.readReg64 .x0).toNat % 8 = 0
  valid : initial s = 0 ∨ initial s = 1
  fieldR : s.mem.canRead (field s) 8 = true
  fieldW : s.mem.canWrite (field s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, owned s a → ¬Contains b 60 a ∧ ¬Contains (s.readReg64 .lr) 4 a ∧ ¬Contains (api b) 12 a
  independent : ∀ a, privateBytes s a → ¬Contains (s.readReg64 .x0) 80 a

structure Ready (b : Word) (u : State) : Prop where
  pc : u.pc = api b
  live : u.status = .Running
  executable : u.mem.canExec u.pc 12 = true
  stack : u.sp.toNat % 16 = 0
  resume : u.readReg64 .lr = b+28

structure Reply (u v : State) (rc : BitVec 32) (refs refs' : Nat) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  outcome : (v.readReg64 .x0).setWidth 32 = rc
  changes : v.mem = u.mem
  released : refs' = if rc = 0 then refs-1 else refs

def prefixTrace (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[]),(b+16,[.read (field s) 8]),(b+20,[])]

def exitTrace (b : Word) (s : State) : List Observation :=
  [(b+44,[]),(b+48,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+52,[.read (frame s) 8,.read (frame s+8) 8]),(b+56,[])]

def skipped (b : Word) (s : State) := prefixTrace b s ++ [(b+40,[])] ++ exitTrace b s

def before (b : Word) (s : State) := prefixTrace b s ++ [(b+24,[])]

def after (b : Word) (s : State) (rc : BitVec 32) : List Observation :=
  [(b+28,[]),(b+32,[])] ++
  (if rc = 0 then [(b+36,[.write (field s) 8]),(b+40,[])] else []) ++ exitTrace b s

end Libp2p.ShellWsaEnd.ARM64
