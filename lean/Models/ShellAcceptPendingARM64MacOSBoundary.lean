import Reference.ShellAcceptPending
import Models.ShellAcceptPendingARM64MacOSRun
namespace Libp2p.ShellAcceptPending.ARM64.MacOS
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
def slotPtr (s : State) (j : Nat) := context s+word (136+8*j)
def frame (s : State) := s.sp-256
def desc (s : State) := frame s+64
def link (s : State) := frame s-8
def low (s : State) := frame s
def stack (s : State) (x : Word) := Contains (low s) 256 x
def output (s : State) (q : Request) (x : Word) :=
  Contains (events s) q.extent x
def pending (s : State) (x : Word) := Contains (context s+136) 128 x
def extra (s : State) (q : Request) (x : Word) :=
  Contains (frame s-128) 128 x ∨ Contains q.errnoCell 4 x
def owned (s : State) (q : Request) (x : Word) := stack s x ∨ output s q x ∨ pending s x ∨ extra s q x
def acceptPC (b : Word) := b-5696
def acceptRet (b : Word) := b+152
def api (b : Word) := b+272
def resume (b : Word) := b+192
def addressBase (b : Word) := b-5248

structure Boundary (b : Word) (s : State) (q : Request) : Prop where
  valid : Valid q
  index : s.mem.read64 (indexPtr s) = q.listener
  pointer : indexPtr s = context s+word (40+8*q.index)
  slots : ∀ j < 16, s.mem.read64 (slotPtr s j) = q.slots j
  extent : s.mem.read64 (events s) = word q.extent
  offset : s.mem.read64 (events s+8) = word q.offset
  count : s.mem.read64 (events s+16) = word q.count
  bounds : (context s).toNat % 8 = 0 ∧ (context s).toNat + 264 ≤ 2^64
  indexBounds : (indexPtr s).toNat % 8 = 0 ∧ (indexPtr s).toNat + 8 ≤ 2^64
  eventBounds : (events s).toNat % 8 = 0 ∧ (events s).toNat + q.extent ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s q p
  distinct : ∀ p, stack s p ∨ output s q p ∨ extra s q p → ¬Contains (context s) 264 p
  indexFree : ∀ p, owned s q p → ¬Contains (indexPtr s) 8 p
  eventFree : ∀ p, output s q p → ¬pending s p ∧ ¬extra s q p
  saveFree : ∀ p, extra s q p → ¬Contains (frame s) 256 p
  readIndex : s.mem.canRead (indexPtr s) 8 = true
  table : ∀ j < 16, s.mem.canRead (slotPtr s j) 8 = true ∧ s.mem.canWrite (slotPtr s j) 8 = true
  header : ∀ j, j+8 ≤ 24 → s.mem.canRead (events s+word j) 8 = true
  data : ∀ j n, j+n ≤ q.extent → s.mem.canWrite (events s+word j) n = true
  fd : q.listener.toNat < 2^31
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 272 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ j : Fin 68, s.readReg64 .lr ≠ b+word (4*j.val)
  separate : ∀ p, owned s q p → ¬Contains b 272 p ∧ ¬Contains (s.readReg64 .lr) 4 p
  stackExtent : 256 ≤ s.sp.toNat
  scratch : ∀ j, j+8 ≤ 256 → s.mem.canRead (frame s+word j) 8 = true ∧
    s.mem.canWrite (frame s+word j) 8 = true
  apiCode : s.mem.canExec (api b) 4 = true
  apiExtent : (api b).toNat + 4 ≤ 2^64
  apiFree : ∀ p, owned s q p → ¬Contains (api b) 4 p
  apiAligned : (api b).toNat % 4 = 0
  openCode : s.mem.canExec (acceptPC b) 4 = true
  openExtent : (acceptPC b).toNat + 4 ≤ 2^64
  openFree : ∀ p, owned s q p → ¬Contains (acceptPC b) 4 p
  openAligned : (acceptPC b).toNat % 4 = 0

end Libp2p.ShellAcceptPending.ARM64.MacOS
