import Models.ShellUdpReadPlan
import Models.ShellUdpReadARM64MacOSRun
namespace Libp2p.ShellUdpRead.ARM64.MacOS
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
  (∀ i : BitVec 5, (i.toNat = 18 ∨ (25 ≤ i.toNat ∧ i.toNat ≤ 28)) →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def context (s : State) := s.readReg64 .x0
def events (s : State) := s.readReg64 .x1
def indexPtr (s : State) := s.readReg64 (.gpr 2)
def socketPtr (s : State) (q : Request) := context s+104+word q.index*8
def frame (s : State) := s.sp-208
def desc (s : State) := frame s+64
def link (s : State) := frame s-8
def low (s : State) := frame s
def stack (s : State) (x : Word) := Contains (low s) 208 x
def temporary (τ : Word) (s : State) (x : Word) := stack s x ∨ Contains τ 4 x

def output (s : State) (q : Request) (x : Word) :=
  Contains (events s) q.extent x
def owned (τ : Word) (s : State) (q : Request) (x : Word) := temporary τ s x ∨ output s q x
def api (b : Word) := b+204
def resume (b : Word) := b+108
def addressBase (b : Word) := b-2592

structure Boundary (τ b : Word) (s : State) (q : Request) : Prop where
  valid : Valid q
  socket : s.mem.read64 (socketPtr s q) = q.socket
  index : s.mem.read64 (indexPtr s) = word q.index
  extent : s.mem.read64 (events s) = word q.extent
  offset : s.mem.read64 (events s+8) = word q.offset
  count : s.mem.read64 (events s+16) = word q.count
  bounds : (context s).toNat % 8 = 0 ∧ (context s).toNat + 136 ≤ 2^64
  indexBounds : (indexPtr s).toNat % 8 = 0 ∧ (indexPtr s).toNat + 8 ≤ 2^64
  eventBounds : (events s).toNat % 8 = 0 ∧ (events s).toNat + q.extent ≤ 2^64
  errnoAlignment : τ.toNat % 4 = 0
  errnoExtent : τ.toNat + 4 ≤ 2^64
  errnoWrite : s.mem.canWrite τ 4 = true
  errnoFree : ∀ x, Contains τ 4 x → ¬stack s x
  stackFree : ∀ p, temporary τ s p → ¬output s q p
  distinct : ∀ p, owned τ s q p → ¬Contains (indexPtr s) 8 p ∧ ¬Contains (context s) 136 p
  readIndex : s.mem.canRead (indexPtr s) 8 = true
  readSocket : s.mem.canRead (socketPtr s q) 8 = true
  header : ∀ j, j+8 ≤ 24 → s.mem.canRead (events s+word j) 8 = true
  data : ∀ j n, j+n ≤ q.extent → s.mem.canWrite (events s+word j) n = true
  fd : q.socket.toNat < 2^31
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 204 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ j : Fin 51, s.readReg64 .lr ≠ b+word (4*j.val)
  separate : ∀ p, owned τ s q p → ¬Contains b 204 p ∧ ¬Contains (s.readReg64 .lr) 4 p
  stackExtent : 208 ≤ s.sp.toNat
  scratch : ∀ j, j+8 ≤ 208 → s.mem.canRead (frame s+word j) 8 = true ∧
    s.mem.canWrite (frame s+word j) 8 = true
  apiCode : s.mem.canExec (api b) 4 = true
  apiExtent : (api b).toNat + 4 ≤ 2^64
  apiFree : ∀ p, owned τ s q p → ¬Contains (api b) 4 p
  apiAligned : (api b).toNat % 4 = 0

end Libp2p.ShellUdpRead.ARM64.MacOS
