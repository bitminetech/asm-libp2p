import Models.MplexEmitARM64Loan
import Requirements.MplexEmitBoundary
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def buffers (s : State) : Addresses := ⟨ptr s,arg s,dst s,receipt s,frame s+128⟩
def localBytes (s : State) := Contains (frame s) 208
def nested (s : State) := Contains (frame s-64) 64
def scratch (s : State) (x : Word) := localBytes s x ∨ nested s x
def data (s : State) (q : Request) (x : Word) :=
  Contains (ptr s) q.extent x ∨ Contains (receipt s) 8 x ∨ Contains (dst s) (span q) x
def owned (s : State) (q : Request) (x : Word) := scratch s x ∨ data s q x
def working (s : State) (q : Request) (x : Word) :=
  Contains (frame s+128) 64 x ∨ nested s x ∨ Contains (ptr s) q.extent x ∨ Contains (dst s) (span q) x
def rest (s : State) (q : Request) (x : Word) :=
  Contains (frame s+96) 112 x ∨ nested s x ∨ data s q x

def instanceAt (b : Word) (s : State) (q : Request) (e : Edge) :=
  context b (frame s) (buffers s) q e (resume b)

def model (s : State) (q : Request) (rs : List Record) (spot : Spot) :=
  memory (writer (buffers s)) (buffers s) q s.mem rs spot

def beforeCall (s : State) (q : Request) (rs : List Record) (e : Edge) :=
  incoming (writer (buffers s)) (buffers s) q
    (writeRecords (writer (buffers s)) (ptr s) (dst s) q s.mem rs) e

def Run (b : Word) (s : State) (q : Request) (initial : Cursor) (t : State) :=
  Chain (Piece b (frame s) (buffers s) q) s t (route q initial)

def outcome (s : State) (q : Request) (initial : Cursor) :=
  result (writer (buffers s)) (ptr s) (dst s) (receipt s) q initial s.mem

def Footprint (s t : State) (q : Request) :=
  (∀ x, t.mem.perm x = s.mem.perm x) ∧ Agree (owned s q) s.mem t.mem

def PreCall (s : State) (q : Request) (rs : List Record) (e : Edge) (v : Invocation) (u : State) :=
  Footprint s u q ∧ (∀ x k, s.mem.canRead x k = true → u.mem.canRead x k = true) ∧
    Args v u ∧ packed v (Memory.read64 u.mem) v.buffers.args ∧
    Agree (scratch s) (beforeCall s q rs e) u.mem

structure Boundary (b : Word) (s : State) (q : Request) (initial : Cursor) : Prop where
  code : HasImage b s.mem
  extent : 1056 ≤ b.toNat ∧ b.toNat + 568 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 272 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 208 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 142, s.readReg64 .lr ≠ b+word (4 * i.val)
  separate : ∀ a, owned s q a → ¬Contains b 568 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  inputRead : s.mem.canRead (arg s) 8 = true ∧ s.mem.canRead (arg s+8) 8 = true ∧
    s.mem.canRead (arg s+16) 8 = true ∧ s.mem.canRead (arg s+24) 8 = true
  receiptWrite : s.mem.canWrite (receipt s) 8 = true
  stackByte : ∀ i < 208, s.mem.canRead (frame s+word i) 1 = true ∧ s.mem.canWrite (frame s+word i) 1 = true
  outputWrite : ∀ i n, i+n ≤ span q → s.mem.canWrite (dst s+word i) n = true
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  inputSpan : (arg s).toNat + 32 ≤ 2^64
  outputSpan : (dst s).toNat + span q ≤ 2^64
  align : (ptr s).toNat % 8 = 0
  inputAlign : (arg s).toNat % 8 = 0
  receiptAlign : (receipt s).toNat % 8 = 0
  receiptSpan : (receipt s).toNat + 8 ≤ 2^64
  receiptApart : ∀ a, Contains (receipt s) 8 a → ¬Contains (ptr s) q.extent a ∧ ¬Contains (dst s) (span q) a
  outputAlign : (dst s).toNat % 8 = 0
  stackApart : ∀ a, scratch s a → ¬data s q a
  inputApart : ∀ a, owned s q a → ¬Contains (arg s) 32 a
  outputApart : ∀ a, Contains (ptr s) q.extent a → ¬Contains (dst s) (span q) a
  zero : initial.used = 0
  valid : Valid q initial
  view : View (writer (buffers s)) Memory.read64 (buffers s) q initial s.mem
  loader : ∀ rs e job, Prefix q initial rs e.src → e.ok q → e.job q = some job →
    ∀ u, PreCall s q rs e (instanceAt b s q e job) u →
      Loaded (instanceAt b s q e job) u ∧ Space (working s q) (instanceAt b s q e job) u ∧
      Borrowed (scratch s) (instanceAt b s q e job) u

end Libp2p.MplexEmit.ARM64
