import Models.ShellClockARM64LinuxRun
namespace Libp2p.ShellClock.ARM64.Linux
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



def entry (s : State) := s.readReg64 .x0
def frame (s : State) := s.sp
def body (s : State) (p : Word) := Contains (frame s) 0 p

def owned (s : State) (p : Word) := body s p ∨ Contains (entry s) 56 p
def origin (b : Word) (j : Nat) := b + word ([16, 80, 112] : List Nat)[j]!
def resume (b : Word) (j : Nat) := b + word ([20, 84, 116] : List Nat)[j]!

structure Boundary (b : Word) (s : State) : Prop where
  bounds : (entry s).toNat % 8 = 0 ∧ (entry s).toNat + 56 ≤ 2^64
  stackFree : ∀ p, body s p → ¬Contains (entry s) 56 p
  read : ∀ j, j+8 ≤ 56 → s.mem.canRead (entry s+word j) 8 = true
  write : ∀ j, j+8 ≤ 56 → s.mem.canWrite (entry s+word j) 8 = true
  writable : ∀ j n, j+n ≤ 56 → s.mem.canWrite (entry s+word j) n = true
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 144 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ j : Fin 36, s.readReg64 .lr ≠ b+word (4*j.val)
  apiCode : ∀ j, j < 3 → s.mem.canExec (origin b j) 4 = true
  apiAligned : ∀ j, j < 3 → (origin b j).toNat % 4 = 0
  apiExtent : ∀ j, j < 3 → (origin b j).toNat + 4 ≤ 2^64
  separate : ∀ p, owned s p → ¬Contains b 144 p ∧ ¬Contains (s.readReg64 .lr) 4 p ∧
    (∀ j, j < 3 → ¬Contains (origin b j) 4 p)

end Libp2p.ShellClock.ARM64.Linux
