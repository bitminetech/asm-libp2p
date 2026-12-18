import Models.QuicEmitARM64Loan
import Requirements.QuicEmitBoundary
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

local instance : StreamHandle.ARM64.Placement := stream_handlePlacement


def buffers (s : State) : Addresses := ⟨ptr s,arg s,dst s,frame s+96⟩
def localBytes (s : State) := Contains (frame s) 128
def nested (s : State) := Contains (frame s-64) 64
def scratch (s : State) (x : Word) := localBytes s x ∨ nested s x
def data (s : State) (q : Request) (x : Word) :=
  Contains (ptr s) q.extent x ∨ Contains (dst s) 8 x
def owned (s : State) (q : Request) (x : Word) := scratch s x ∨ data s q x
def working (s : State) (q : Request) (x : Word) :=
  Contains (frame s+96) 32 x ∨ nested s x ∨ Contains (ptr s) q.extent x
def rest (s : State) (q : Request) (x : Word) :=
  Contains (frame s+96) 32 x ∨ nested s x ∨ data s q x

def instanceAt (b : Word) (s : State) (q : Request) (e : Edge) :=
  context b (frame s) (buffers s) q e (resume b)

def model (s : State) (q : Request) (rs : List Record) (spot : Spot) :=
  memory (writer (buffers s)) (buffers s) q s.mem rs spot

def beforeCall (s : State) (q : Request) (rs : List Record) (e : Edge) :=
  incoming (writer (buffers s)) (buffers s) q
    (writeRecords (writer (buffers s)) (ptr s) q s.mem rs) e

def Run (b : Word) (s : State) (q : Request) (initial : Cursor) (t : State) :=
  Chain (Piece b (frame s) (buffers s) q) s t (route q initial)

def outcome (s : State) (q : Request) (initial : Cursor) :=
  result (writer (buffers s)) (ptr s) (dst s) q initial s.mem

def Footprint (s t : State) (q : Request) :=
  (∀ x, t.mem.perm x = s.mem.perm x) ∧ Agree (owned s q) s.mem t.mem

def PreCall (s : State) (q : Request) (rs : List Record) (e : Edge) (v : Invocation) (u : State) :=
  Footprint s u q ∧ (∀ x k, s.mem.canRead x k = true → u.mem.canRead x k = true) ∧
    Args v u ∧ packed v (Memory.read64 u.mem) (second v) ∧
    Agree (scratch s) (beforeCall s q rs e) u.mem

structure Boundary (b : Word) (s : State) (q : Request) (initial : Cursor) : Prop where
  code : HasImage b s.mem
  extent : 73712 ≤ b.toNat ∧ b.toNat + 632 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 192 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 128 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 158, s.readReg64 .lr ≠ b+word (4 * i.val)
  separate : ∀ a, owned s q a → ¬Contains b 632 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  inputRead : s.mem.canRead (arg s) 8 = true ∧ s.mem.canRead (arg s+8) 8 = true
  outputWrite : s.mem.canWrite (dst s) 8 = true
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  inputSpan : (arg s).toNat + 16 ≤ 2^64
  outputSpan : (dst s).toNat + 8 ≤ 2^64
  align : (ptr s).toNat % 8 = 0
  inputAlign : (arg s).toNat % 8 = 0
  outputAlign : (dst s).toNat % 8 = 0
  stackApart : ∀ a, scratch s a → ¬data s q a
  inputApart : ∀ a, owned s q a → ¬Contains (arg s) 16 a
  outputApart : ∀ a, Contains (ptr s) q.extent a → ¬Contains (dst s) 8 a
  valid : Valid q initial
  view : View (writer (buffers s)) Memory.read64 (buffers s) q initial s.mem
  loader : ∀ rs e job, Prefix q initial rs e.src → e.ok q → e.job q = some job →
    ∀ u, PreCall s q rs e (instanceAt b s q e job) u →
      Loaded (instanceAt b s q e job) u ∧ Space (working s q) (instanceAt b s q e job) u ∧
      Borrowed (scratch s) (instanceAt b s q e job) u

end Libp2p.QuicEmit.ARM64
