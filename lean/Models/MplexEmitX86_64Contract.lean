import Models.MplexEmitX86_64Loan
import Requirements.MplexEmitBoundary
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


def buffers (s : Cpu) : Addresses := ⟨ptr s,arg s,dst s,receipt s,frame s+64⟩
def localBytes (s : Cpu) := Region (frame s) 200
def nested (s : Cpu) := Region (frame s-88) 88
def scratch (s : Cpu) (x : Word) := localBytes s x ∨ nested s x
def data (s : Cpu) (q : Request) (x : Word) :=
  Region (ptr s) q.extent x ∨ Region (receipt s) 8 x ∨ Region (dst s) (span q) x
def owned (s : Cpu) (q : Request) (x : Word) := scratch s x ∨ data s q x
def working (s : Cpu) (q : Request) (x : Word) :=
  Region (frame s+64) 64 x ∨ nested s x ∨ Region (ptr s) q.extent x ∨ Region (dst s) (span q) x
def rest (s : Cpu) (q : Request) (x : Word) :=
  Region (frame s) 152 x ∨ nested s x ∨ data s q x

def instanceAt (b : Word) (s : Cpu) (q : Request) (e : Edge) :=
  context b (frame s) (buffers s) q e (resume b)

def model (s : Cpu) (q : Request) (rs : List Record) (spot : Spot) :=
  memory (writer (buffers s)) (buffers s) q s.mem rs spot

def beforeCall (s : Cpu) (q : Request) (rs : List Record) (e : Edge) :=
  incoming (writer (buffers s)) (buffers s) q
    (writeRecords (writer (buffers s)) (ptr s) (dst s) q s.mem rs) e

def Run (r : Rights) (b : Word) (s : Cpu) (q : Request) (initial : Cursor) (t : Cpu) :=
  Chain (Piece r b (frame s) (buffers s) q) s t (route q initial)

def outcome (s : Cpu) (q : Request) (initial : Cursor) :=
  result (writer (buffers s)) (ptr s) (dst s) (receipt s) q initial s.mem

def Footprint (s t : Cpu) (q : Request) :=
  Agree (owned s q) s.mem t.mem

def PreCall (s : Cpu) (q : Request) (rs : List Record) (e : Edge) (v : Invocation) (u : Cpu) :=
  Footprint s u q ∧ Args v u ∧ packed v (read u.mem) v.buffers.args ∧
    Agree (scratch s) (beforeCall s q rs e) u.mem

structure Boundary (r : Rights) (b : Word) (s : Cpu) (q : Request) (initial : Cursor) : Prop where
  codeImage : ImageLoaded b s.mem
  extent : 1200 ≤ b.toNat ∧ b.toNat + image.length ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 288 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  childCanonical : ∀ job, canonical (target b job) = true
  branches : ∀ off ∈ offsets, canonical (b+word off) = true
  stack : ∀ i, i+8 ≤ 200 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  linkR : r.read (link s) 8
  returnR : r.read s.regs.rsp 8
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧ ¬Region s.regs.rsp 8 a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  inputRead : r.read (arg s) 8 ∧ r.read (arg s+8) 8 ∧
    r.read (arg s+16) 8 ∧ r.read (arg s+24) 8
  receiptWrite : r.write (receipt s) 8
  stackByte : ∀ i < 200, r.read (frame s+word i) 1 ∧ r.write (frame s+word i) 1
  outputWrite : ∀ i n, i+n ≤ span q → r.write (dst s+word i) n
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  inputSpan : (arg s).toNat + 32 ≤ 2^64
  outputSpan : (dst s).toNat + span q ≤ 2^64
  align : (ptr s).toNat % 8 = 0
  inputAlign : (arg s).toNat % 8 = 0
  receiptAlign : (receipt s).toNat % 8 = 0
  receiptSpan : (receipt s).toNat + 8 ≤ 2^64
  receiptApart : ∀ a, Region (receipt s) 8 a → ¬Region (ptr s) q.extent a ∧ ¬Region (dst s) (span q) a
  outputAlign : (dst s).toNat % 8 = 0
  stackApart : ∀ a, scratch s a → ¬data s q a
  inputApart : ∀ a, owned s q a → ¬Region (arg s) 32 a
  outputApart : ∀ a, Region (ptr s) q.extent a → ¬Region (dst s) (span q) a
  zero : initial.used = 0
  valid : Valid q initial
  view : View (writer (buffers s)) read (buffers s) q initial s.mem
  loader : ∀ rs e job, Prefix q initial rs e.src → e.ok q → e.job q = some job →
    ∀ u, PreCall s q rs e (instanceAt b s q e job) u →
      Loaded r (instanceAt b s q e job) u ∧ Space (working s q) (instanceAt b s q e job) u ∧
      Borrowed (scratch s) (instanceAt b s q e job) u

end Libp2p.MplexEmit.X86_64
