import Models.ShellAcceptOneARM64MacOSRun
import Models.ShellPrepareARM64Contract
namespace Libp2p.ShellAcceptOne.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
def Kept (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def Preserved (s t : State) := Kept s t ∧ t.pc = s.readReg64 .lr ∧
  t.sp = s.sp ∧ t.status = .Running


def context (s : State) := s.readReg64 .x0
def listener (s : State) := s.mem.read64 (context s)
def peerPtr (s : State) := s.readReg64 .x1
def lengthPtr (s : State) := s.readReg64 (.gpr 2)
def peerArea (s : State) (p : Word) := Contains (peerPtr s) 128 p ∨ Contains (lengthPtr s) 8 p
def PeerEq (s : State) (x y : Memory) :=
  ∀ p, peerArea s p → y.cells p = x.cells p

def frame (s : State) := s.sp-32
def slot (s : State) := frame s+16
def down (s : State) := frame s
def SetupPC (b : Word) := b-272
def SetupRet (b : Word) := b+52
namespace Setup
def frame (s : State) := (down s) - 32
def requestPtr (s : State) := (context s)
def output (s : State) := (context s+40)
def body (s : State) (a : Word) := Contains (frame s) 32 a
def scratch (s : State) (a : Word) := Contains (frame s-32) 32 a
def privateBytes (s : State) (a : Word) := body s a ∨ scratch s a
def owned (s : State) (a : Word) := privateBytes s a ∨ Contains (output s) 8 a
def inputs (s : State) := [requestPtr s,requestPtr s+8,requestPtr s+16,requestPtr s+24,requestPtr s+32]

structure Grants (b : Word) (s : State) : Prop where
  code : ShellPrepare.ARM64.HasImage (SetupPC b) s.mem
  codeExtent : (SetupPC b).toNat + 124 ≤ 2^64
  stackAlignment : (down s).toNat % 16 = 0
  stackExtent : 64 ≤ (down s).toNat
  returnExecutable : s.mem.canExec (SetupRet b) 4 = true
  returnAlignment : (SetupRet b).toNat % 4 = 0
  returnOutside : ∀ i : Fin 30, (SetupRet b) ≠ (SetupPC b)+word (4*i.val)
  apiCode : s.mem.canExec (ShellPrepare.ARM64.api (SetupPC b)) 4 = true
  apiAligned : (ShellPrepare.ARM64.api (SetupPC b)).toNat % 4 = 0
  apiExtent : (ShellPrepare.ARM64.api (SetupPC b)).toNat + 4 ≤ 2^64
  placement : 64 ≤ (SetupPC b).toNat
  childCode : ShellFcntl.ARM64.HasImage (ShellPrepare.ARM64.child (SetupPC b)) s.mem
  childApi : s.mem.canExec (ShellFcntl.ARM64.api (ShellPrepare.ARM64.child (SetupPC b))) 4 = true
  childAligned : (ShellFcntl.ARM64.api (ShellPrepare.ARM64.child (SetupPC b))).toNat % 4 = 0
  continuation : ∀ first, s.mem.canExec (ShellPrepare.ARM64.resume (SetupPC b) first) 4 = true ∧ (ShellPrepare.ARM64.resume (SetupPC b) first).toNat % 4 = 0
  outside : ∀ first, ∀ i : Fin 15, ShellPrepare.ARM64.resume (SetupPC b) first ≠ ShellPrepare.ARM64.child (SetupPC b) + word (4*i.val)
  layout : ∀ p ∈ output s :: inputs s, p.toNat % 8 = 0 ∧ p.toNat+8 ≤ 2^64
  extent : (requestPtr s).toNat + 40 ≤ 2^64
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
  separate : ∀ a, owned s a → ¬Contains (SetupPC b) 120 a ∧ ¬Contains (SetupRet b) 4 a ∧ ¬Contains (ShellPrepare.ARM64.api (SetupPC b)) 4 a
  childFree : ∀ a, owned s a → ¬Contains (ShellPrepare.ARM64.child (SetupPC b)) 60 a ∧
    (∀ first, ¬Contains (ShellPrepare.ARM64.resume (SetupPC b) first) 4 a) ∧ ¬Contains (ShellFcntl.ARM64.api (ShellPrepare.ARM64.child (SetupPC b))) 4 a

end Setup

def openPC (b : Word) := b+112
def openRet (b : Word) := b+20
def errorPC (b : Word) := b+116
def errorRet (b : Word) := b+68
def closePC (b : Word) := b+120
def closeRet (b : Word) := b+100
def options (s : State) := [context s+8,context s+16,context s+24,context s+32]
def body (s : State) (p : Word) := Contains (frame s) 32 p
def work (τ : Word) (s : State) (p : Word) :=
  Setup.owned s p ∨ Contains τ 4 p
def transient (τ : Word) (s : State) (p : Word) := Contains (context s) 8 p ∨ work τ s p
def allowedWrites (τ : Word) (s : State) (p : Word) := transient τ s p ∨ peerArea s p
def owned (τ : Word) (s : State) (p : Word) := body s p ∨ allowedWrites τ s p

structure Boundary (τ : Word) (b : Word) (s : State) : Prop where
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 124 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 96 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 28, s.readReg64 .lr ≠ b+word (4*i.val)
  placement : 272 ≤ b.toNat
  openCode : s.mem.canExec (openPC b) 4 = true
  openAlign : (openPC b).toNat % 4 = 0
  openExtent : (openPC b).toNat + 4 ≤ 2^64
  errorCode : s.mem.canExec (errorPC b) 4 = true
  errorAlign : (errorPC b).toNat % 4 = 0
  errorExtent : (errorPC b).toNat + 4 ≤ 2^64
  closeCode : s.mem.canExec (closePC b) 4 = true
  closeAlign : (closePC b).toNat % 4 = 0
  closeExtent : (closePC b).toNat + 4 ≤ 2^64
  setup : Setup.Grants b s
  setupFree : ∀ p, owned τ s p → ¬Contains (SetupPC b) 120 p ∧ ¬Contains (ShellPrepare.ARM64.api (SetupPC b)) 4 p
  aligned : (context s).toNat % 8 = 0
  extent : (context s).toNat + 48 ≤ 2^64
  independent : ∀ p, Contains (context s) 8 p → ¬body s p ∧ ¬work τ s p
  stackFree : ∀ p, body s p → ¬allowedWrites τ s p
  buffers : ∀ p, peerArea s p → ¬transient τ s p
  distinct : ∀ p, Contains (peerPtr s) 128 p → ¬Contains (lengthPtr s) 8 p
  addressLayout : (peerPtr s).toNat % 8 = 0 ∧ (peerPtr s).toNat + 128 ≤ 2^64
  lengthLayout : (lengthPtr s).toNat % 8 = 0 ∧ (lengthPtr s).toNat + 8 ≤ 2^64
  size : s.mem.read64 (lengthPtr s) = 128
  addressW : s.mem.canWrite (peerPtr s) 128 = true
  lengthR : s.mem.canRead (lengthPtr s) 4 = true
  lengthW : s.mem.canWrite (lengthPtr s) 4 = true
  commands : s.mem.read64 (context s+8) = 4 ∧ s.mem.read64 (context s+16) = 4 ∧
    s.mem.read64 (context s+24) = 2 ∧ s.mem.read64 (context s+32) = 1
  sources : ∀ x ∈ options s, ∀ p, Contains x 8 p → ¬owned τ s p
  errnoAlignment : τ.toNat % 4 = 0
  errnoExtent : τ.toNat + 4 ≤ 2^64
  errnoRead : s.mem.canRead τ 4 = true
  errnoFree : ∀ p, Contains τ 4 p → ¬Setup.owned s p
  childFree : ∀ p, owned τ s p → ¬Contains (ShellPrepare.ARM64.child (SetupPC b)) 60 p ∧
    ¬Contains (ShellFcntl.ARM64.api (ShellPrepare.ARM64.child (SetupPC b))) 4 p
  contextR : s.mem.canRead (context s) 8 = true
  contextW : s.mem.canWrite (context s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ p, owned τ s p → ¬Contains b 112 p ∧ ¬Contains (s.readReg64 .lr) 4 p ∧
    ¬Contains (openPC b) 4 p ∧ ¬Contains (errorPC b) 4 p ∧ ¬Contains (closePC b) 4 p

end Libp2p.ShellAcceptOne.ARM64.MacOS
