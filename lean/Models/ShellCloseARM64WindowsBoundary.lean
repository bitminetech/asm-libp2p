import Models.ShellWsaEndARM64Contract
import Models.ShellCloseARM64WindowsRun
namespace Libp2p.ShellClose.ARM64.Windows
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

def context (s : State) := s.readReg64 .x0
def size (s : State) := s.mem.read64 (context s)
def capacity (s : State) := (s.mem.read64 (context s+8)).toNat
def stride (s : State) := s.mem.read64 (context s+24)
def entries (s : State) := s.mem.read64 (context s+88)
def started (s : State) := s.mem.read64 (context s+72)
def descriptors (s : State) :=
  sockets (s.mem.read64) 0 24 (context s+40) ++
  sockets (s.mem.read64) (stride s) (capacity s) (context s+entries s)
def frame (s : State) := s.sp-48
def api (b : Word) := b+213816
def resume (b : Word) := b+100
def body (s : State) (p : Word) := Contains (frame s) 48 p
def output (s : State) (p : Word) := Contains (context s) (size s).toNat p
def startBase (b : Word) := b-6528
def native (s : State) (p : Word) := Contains (frame s - 32) 32 p
def stack (s : State) (p : Word) := body s p ∨ native s p
def owned (s : State) (p : Word) := stack s p ∨ output s p

structure Boundary (b : Word) (s : State) : Prop where
  bounds : (context s).toNat % 8 = 0 ∧ 8 ≤ (size s).toNat ∧ (context s).toNat + (size s).toNat ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s p
  header : 264 ≤ (size s).toNat
  count : 0 < capacity s ∧ capacity s ≤ 65536
  step : 32 ≤ (stride s).toNat ∧ (stride s).toNat % 8 = 0
  startOffset : 264 ≤ (entries s).toNat ∧ (entries s).toNat % 8 = 0
  span : (entries s).toNat + capacity s * (stride s).toNat ≤ (size s).toNat
  unique : (released (descriptors s)).Nodup
  exclusive : ∀ fd ∈ released (descriptors s), fd ≠ noneSocket
  flag : started s = 0 ∨ started s = 1
  read : ∀ j, j+8 ≤ (size s).toNat → s.mem.canRead (context s+word j) 8 = true
  write : ∀ j, j+8 ≤ (size s).toNat → s.mem.canWrite (context s+word j) 8 = true
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 164 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ j : Fin 41, s.readReg64 .lr ≠ b+word (4*j.val)
  separate : ∀ p, owned s p → ¬Contains b 164 p ∧ ¬Contains (s.readReg64 .lr) 4 p
  stackExtent : 80 ≤ s.sp.toNat
  scratch : ∀ j, j+8 ≤ 48 → s.mem.canRead (frame s+word j) 8 = true ∧
    s.mem.canWrite (frame s+word j) 8 = true
  apiCode : s.mem.canExec (api b) 12 = true
  apiExtent : (api b).toNat + 12 ≤ 2^64
  apiFree : ∀ p, owned s p → ¬Contains (api b) 12 p
  apiAligned : (api b).toNat % 4 = 0

end Libp2p.ShellClose.ARM64.Windows
