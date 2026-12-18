import Models.ShellFlushPlan
import Models.ShellFlushARM64MacOSRun
namespace Libp2p.ShellFlush.ARM64.MacOS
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
def used (s : State) := (s.mem.read64 (context s+24)).toNat
def payload (s : State) := context s + 32
def frame (s : State) := s.sp-144
def desc (s : State) := frame s+96
def link (s : State) := frame s-8
def low (s : State) := frame s-16
def entry (s : State) (x : Word) := Contains (context s) (32+used s) x
def stack (s : State) (x : Word) := Contains (low s) 160 x
def temporary (τ : Word) (s : State) (x : Word) := stack s x ∨ Contains τ 4 x

def output (s : State) (q : ShellConnEvent.Request) (x : Word) :=
  entry s x ∨ Contains (events s) q.extent x
def owned (τ : Word) (s : State) (q : ShellConnEvent.Request) (x : Word) := temporary τ s x ∨ output s q x
def api (b : Word) := b+288
def resume (b : Word) := b+96
def moveBase (b : Word) := b+304
def dropBase (b : Word) := b-144
def eventBase (b : Word) := b-240
def errnoBase (b : Word) := b+292

structure Boundary (τ b : Word) (s : State) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) : Prop where
  limit : used s ≤ 1073741824
  valid : ShellConnEvent.Valid q
  lease : ShellDrop.Eligible l
  socket : s.mem.read64 (context s) = l.socket
  handle : s.mem.read64 (context s+8) = q.handle
  extent : s.mem.read64 (events s) = word q.extent
  offset : s.mem.read64 (events s+8) = word q.offset
  count : s.mem.read64 (events s+16) = word q.count
  bounds : (context s).toNat % 8 = 0 ∧ (context s).toNat + 32 + used s < 2^64
  eventBounds : (events s).toNat % 8 = 0 ∧ (events s).toNat + q.extent ≤ 2^64
  errnoAlignment : τ.toNat % 4 = 0
  errnoExtent : τ.toNat + 4 ≤ 2^64
  errnoRead : s.mem.canRead τ 4 = true
  errnoFree : ∀ x, Contains τ 4 x → ¬stack s x
  stackFree : ∀ p, temporary τ s p → ¬output s q p
  distinct : ∀ p, entry s p → ¬Contains (events s) q.extent p
  read : ∀ j, j+8 ≤ 32 → s.mem.canRead (context s+word j) 8 = true
  write : s.mem.canWrite (context s+24) 8 = true
  header : ∀ j, j+8 ≤ 24 → s.mem.canRead (events s+word j) 8 = true
  data : ∀ j n, j+n ≤ used s → s.mem.canRead (payload s+word j) n = true
  fd : l.socket.toNat < 2^31
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 288 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ j : Fin 72, s.readReg64 .lr ≠ b+word (4*j.val)
  separate : ∀ p, owned τ s q p → ¬Contains b 288 p ∧ ¬Contains (s.readReg64 .lr) 4 p
  stackExtent : 160 ≤ s.sp.toNat
  scratch : ∀ j, j+8 ≤ 144 → s.mem.canRead (frame s+word j) 8 = true ∧
    s.mem.canWrite (frame s+word j) 8 = true
  apiCode : s.mem.canExec (api b) 4 = true
  apiExtent : (api b).toNat + 4 ≤ 2^64
  apiFree : ∀ p, owned τ s q p → ¬Contains (api b) 4 p
  apiAligned : (api b).toNat % 4 = 0
  errorCode : s.mem.canExec (errnoBase b) 4 = true
  errorExtent : (errnoBase b).toNat + 4 ≤ 2^64
  errorFree : ∀ p, owned τ s q p → ¬Contains (errnoBase b) 4 p
  errorAligned : (errnoBase b).toNat % 4 = 0

end Libp2p.ShellFlush.ARM64.MacOS
