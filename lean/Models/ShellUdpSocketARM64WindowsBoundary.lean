import Models.ShellUdpSocketARM64WindowsRun
import Models.ShellNonblockARM64Contract
import Models.ShellNoConnresetARM64Contract
namespace Libp2p.ShellUdpSocket.ARM64.Windows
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
def family (s : State) := s.mem.read64 (context s)
def frame (s : State) := s.sp-32
def slot (s : State) := frame s+16
def down (s : State) := frame s
def SetupPC (b : Word) := b-544
def SetupRet (b : Word) := b+52
namespace Setup
def frame (s : State) := (down s) - 32
def field (s : State) := (context s)
def privateBytes (s : State) (a : Word) := Contains (frame s) 32 a


structure Grants (b : Word) (s : State) : Prop where
  code : ShellNonblock.ARM64.HasImage (SetupPC b) s.mem
  codeExtent : (SetupPC b).toNat + 60 ≤ 2^64
  stackAlignment : (down s).toNat % 16 = 0
  stackExtent : 32 ≤ (down s).toNat
  returnExecutable : s.mem.canExec (SetupRet b) 4 = true
  returnAlignment : (SetupRet b).toNat % 4 = 0
  returnOutside : ∀ i : Fin 15, (SetupRet b) ≠ (SetupPC b)+word (4*i.val)
  apiCode : s.mem.canExec (ShellNonblock.ARM64.api (SetupPC b)) 12 = true
  apiAligned : (ShellNonblock.ARM64.api (SetupPC b)).toNat % 4 = 0
  apiExtent : (ShellNonblock.ARM64.api (SetupPC b)).toNat + 12 ≤ 2^64
  bounds : (context s).toNat + 8 ≤ 2^64
  aligned : (context s).toNat % 8 = 0
  fieldR : s.mem.canRead (field s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, privateBytes s a → ¬Contains (SetupPC b) 60 a ∧ ¬Contains (SetupRet b) 4 a ∧ ¬Contains (ShellNonblock.ARM64.api (SetupPC b)) 12 a
  independent : ∀ a, privateBytes s a → ¬Contains (context s) 8 a

end Setup

def ResetPC (b : Word) := b-80
def ResetRet (b : Word) := b+64
namespace Reset
def frame (s : State) := (down s) - 32
def field (s : State) := (context s)
def privateBytes (s : State) (a : Word) := Contains (frame s) 32 a


structure Grants (b : Word) (s : State) : Prop where
  code : ShellNoConnreset.ARM64.HasImage (ResetPC b) s.mem
  codeExtent : (ResetPC b).toNat + 80 ≤ 2^64
  stackAlignment : (down s).toNat % 16 = 0
  stackExtent : 32 ≤ (down s).toNat
  returnExecutable : s.mem.canExec (ResetRet b) 4 = true
  returnAlignment : (ResetRet b).toNat % 4 = 0
  returnOutside : ∀ i : Fin 20, (ResetRet b) ≠ (ResetPC b)+word (4*i.val)
  apiCode : s.mem.canExec (ShellNoConnreset.ARM64.api (ResetPC b)) 12 = true
  apiAligned : (ShellNoConnreset.ARM64.api (ResetPC b)).toNat % 4 = 0
  apiExtent : (ShellNoConnreset.ARM64.api (ResetPC b)).toNat + 12 ≤ 2^64
  bounds : (context s).toNat + 8 ≤ 2^64
  aligned : (context s).toNat % 8 = 0
  fieldR : s.mem.canRead (field s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, privateBytes s a → ¬Contains (ResetPC b) 80 a ∧ ¬Contains (ResetRet b) 4 a ∧ ¬Contains (ShellNoConnreset.ARM64.api (ResetPC b)) 12 a
  independent : ∀ a, privateBytes s a → ¬Contains (context s) 8 a

end Reset

def openPC (b : Word) := b+219744
def openRet (b : Word) := b+28
def errorPC (b : Word) := b+219672
def errorRet (b : Word) := b+72
def closePC (b : Word) := b+219720
def closeRet (b : Word) := b+104
def body (s : State) (p : Word) := Contains (frame s) 32 p
def work (s : State) (p : Word) :=
  Setup.privateBytes s p ∨ Reset.privateBytes s p
def transient (s : State) (p : Word) := Contains (context s) 8 p ∨ work s p
def owned (s : State) (p : Word) := body s p ∨ transient s p

structure Boundary (b : Word) (s : State) : Prop where
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 116 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 64 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 29, s.readReg64 .lr ≠ b+word (4*i.val)
  placement : 544 ≤ b.toNat
  openCode : s.mem.canExec (openPC b) 12 = true
  openAlign : (openPC b).toNat % 4 = 0
  openExtent : (openPC b).toNat + 12 ≤ 2^64
  errorCode : s.mem.canExec (errorPC b) 12 = true
  errorAlign : (errorPC b).toNat % 4 = 0
  errorExtent : (errorPC b).toNat + 12 ≤ 2^64
  closeCode : s.mem.canExec (closePC b) 12 = true
  closeAlign : (closePC b).toNat % 4 = 0
  closeExtent : (closePC b).toNat + 12 ≤ 2^64
  setup : Setup.Grants b s
  setupFree : ∀ p, owned s p → ¬Contains (SetupPC b) 60 p ∧ ¬Contains (ShellNonblock.ARM64.api (SetupPC b)) 12 p
  reset : Reset.Grants b s
  resetFree : ∀ p, owned s p → ¬Contains (ResetPC b) 80 p ∧ ¬Contains (ShellNoConnreset.ARM64.api (ResetPC b)) 12 p
  aligned : (context s).toNat % 8 = 0
  extent : (context s).toNat + 8 ≤ 2^64
  independent : ∀ p, Contains (context s) 8 p → ¬body s p ∧ ¬work s p
  stackFree : ∀ p, body s p → ¬transient s p
  contextR : s.mem.canRead (context s) 8 = true
  contextW : s.mem.canWrite (context s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ p, owned s p → ¬Contains b 116 p ∧ ¬Contains (s.readReg64 .lr) 4 p ∧
    ¬Contains (openPC b) 12 p ∧ ¬Contains (errorPC b) 12 p ∧ ¬Contains (closePC b) 12 p

end Libp2p.ShellUdpSocket.ARM64.Windows
