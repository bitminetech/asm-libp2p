import Requirements.ShellLayoutARM64
import Models.ShellWsaStartARM64Contract
import Models.ShellInitARM64WindowsRun
namespace Libp2p.ShellInit.ARM64.Windows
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



def Held (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 28 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def context (s : State) := s.readReg64 .x1
def input (s : State) := s.readReg64 .x0
def size (s : State) := s.mem.read64 (context s)
def params (s : State) := ShellLayout.ARM64.params s
def frame (s : State) := s.sp-80
def layout (s : State) := frame s+32
def layoutBase (b : Word) := b-240
def resume (b : Word) := b+20
def body (s : State) (p : Word) := Contains (frame s) 80 p
def output (s : State) (p : Word) := Contains (context s) (size s).toNat p
def startBase (b : Word) := b-1328
def native (s : State) (p : Word) := Contains (frame s - 448) 448 p
def stack (s : State) (p : Word) := body s p ∨ native s p
def owned (s : State) (p : Word) := stack s p ∨ output s p

structure Boundary (b : Word) (s : State) : Prop where
  bounds : (context s).toNat % 8 = 0 ∧ 8 ≤ (size s).toNat ∧ (context s).toNat + (size s).toNat ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s p
  inputFree : ∀ p, owned s p → ¬Contains (input s) 16 p
  read : s.mem.canRead (context s) 8 = true
  write : ∀ j, j+8 ≤ (size s).toNat → s.mem.canWrite (context s+word j) 8 = true
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 172 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ j : Fin 43, s.readReg64 .lr ≠ b+word (4*j.val)
  separate : ∀ p, owned s p → ¬Contains b 172 p ∧ ¬Contains (s.readReg64 .lr) 4 p
  stackExtent : 528 ≤ s.sp.toNat
  scratch : ∀ j, j+8 ≤ 80 → s.mem.canRead (frame s+word j) 8 = true ∧
    s.mem.canWrite (frame s+word j) 8 = true
  leafLoaded : ShellLayout.ARM64.HasImage (layoutBase b) s.mem
  leafCodeExtent : (layoutBase b).toNat + 120 ≤ 2 ^ 64
  leafCapacityReadable : s.mem.canRead (input s) 8 = true
  leafBufferReadable : s.mem.canRead (input s + 8) 8 = true
  leafOutputWritable : ∀ k : Fin 6, s.mem.canWrite (layout s + BitVec.ofNat 64 (8 * k.val)) 8 = true
  leafInputAligned : (input s).toNat % 8 = 0
  leafOutputAligned : (layout s).toNat % 8 = 0
  leafInputExtent : (input s).toNat + 16 ≤ 2 ^ 64
  leafOutputExtent : (layout s).toNat + 48 ≤ 2 ^ 64
  leafInputSeparate : ∀ i : Fin 16, ∀ j : Fin 48,
    input s + BitVec.ofNat 64 i.val ≠ layout s + BitVec.ofNat 64 j.val
  leafCodeSeparate : ∀ i : Fin 48, ∀ j : Fin 120,
    layout s + BitVec.ofNat 64 i.val ≠ (layoutBase b) + BitVec.ofNat 64 j.val
  leafStackAligned : (frame s).toNat % 16 = 0
  leafReturnAligned : (resume b).toNat % 4 = 0
  leafReturnExecutable : s.mem.canExec (resume b) 4 = true
  leafReturnOutside : ∀ i : Fin ShellLayout.ARM64.words.length,
    resume b ≠ (layoutBase b) + BitVec.ofNat 64 (4 * i.val)
  leafFree : ∀ p, owned s p → ¬Contains (layoutBase b) 120 p

end Libp2p.ShellInit.ARM64.Windows
