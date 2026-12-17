import Models.ShellFcntlARM64Contract
import Models.ShellPrepareARM64Run
namespace Libp2p.ShellPrepare.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def frame (s : State) := s.sp - 32
def Kept (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def Preserved (s t : State) := Kept s t ∧ t.pc = s.readReg64 .lr ∧
  t.sp = s.sp ∧ t.status = .Running

def requestPtr (s : State) := s.readReg64 .x0
def output (s : State) := s.readReg64 .x1
def api (b : Word) := b+120
def child (b : Word) := b-64
def body (s : State) (a : Word) := Contains (frame s) 32 a
def scratch (s : State) (a : Word) := Contains (frame s-32) 32 a
def privateBytes (s : State) (a : Word) := body s a ∨ scratch s a
def owned (s : State) (a : Word) := privateBytes s a ∨ Contains (output s) 8 a
def inputs (s : State) := [requestPtr s,requestPtr s+8,requestPtr s+16,requestPtr s+24,requestPtr s+32]
def fd (s : State) := s.mem.read64 (requestPtr s)
def command (s : State) (first : Bool) := requestPtr s + (if first then 8 else 24)
def value (s : State) (first : Bool) := requestPtr s + (if first then 16 else 32)
def resume (b : Word) (first : Bool) := b + (if first then 32 else 56)

structure Boundary (b : Word) (s : State) : Prop where
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 124 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 64 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 30, s.readReg64 .lr ≠ b+word (4*i.val)
  apiCode : s.mem.canExec (api b) 4 = true
  apiAligned : (api b).toNat % 4 = 0
  apiExtent : (api b).toNat + 4 ≤ 2^64
  placement : 64 ≤ b.toNat
  childCode : ShellFcntl.ARM64.HasImage (child b) s.mem
  childApi : s.mem.canExec (ShellFcntl.ARM64.api (child b)) 4 = true
  childAligned : (ShellFcntl.ARM64.api (child b)).toNat % 4 = 0
  continuation : ∀ first, s.mem.canExec (resume b first) 4 = true ∧ (resume b first).toNat % 4 = 0
  outside : ∀ first, ∀ i : Fin 15, resume b first ≠ child b + word (4*i.val)
  layout : ∀ p ∈ output s :: inputs s, p.toNat % 8 = 0 ∧ p.toNat+8 ≤ 2^64
  extent : (requestPtr s).toNat + 40 ≤ 2^64
  commands : s.mem.read64 (requestPtr s+8) = 4 ∧ s.mem.read64 (requestPtr s+16) = 4 ∧
    s.mem.read64 (requestPtr s+24) = 2 ∧ s.mem.read64 (requestPtr s+32) = 1
  sources : ∀ p ∈ inputs s, ∀ a, Contains p 8 a → ¬owned s a
  outFree : ∀ a, Contains (output s) 8 a → ¬privateBytes s a
  stackFree : ∀ a, body s a → ¬scratch s a
  args : ∀ p ∈ inputs s, s.mem.canRead p 8 = true
  optionRead : s.mem.canRead (requestPtr s+32) 4 = true
  outR : s.mem.canRead (output s) 8 = true
  outW : s.mem.canWrite (output s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  childStack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s-32+word i) 8 = true ∧
    s.mem.canWrite (frame s-32+word i) 8 = true
  separate : ∀ a, owned s a → ¬Contains b 120 a ∧ ¬Contains (s.readReg64 .lr) 4 a ∧ ¬Contains (api b) 4 a
  childFree : ∀ a, owned s a → ¬Contains (child b) 60 a ∧
    (∀ first, ¬Contains (resume b first) 4 a) ∧ ¬Contains (ShellFcntl.ARM64.api (child b)) 4 a

end Libp2p.ShellPrepare.ARM64
