import Models.OnAcceptedX86_64Segments

namespace Libp2p.OnAccepted.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ins (s : Cpu) := write (saved s) (frame s+16) (out s)
def flag (s : Cpu) := write (ins s) (frame s+32) 0
def prepared (s : Cpu) (q : Request) := write (flag s) (frame s+40) q.allocation.now
def called (b : Word) (s : Cpu) (q : Request) :=
  { s with regs := {s.regs with rsp := link s, rsi := frame s+32, rdx := frame s+48}, rip := b+13488, mem := write (prepared s q) (link s) (b+50) }
def allocated (b : Word) (s : Cpu) (q : Request) :=
  ConnNew.X86_64.result (b+13488) (called b s q) q.allocation
def release (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  ConnFree.reference write ConnFree.X86_64.zero32
    (fun w => write (write w (link s-8) q.release.heap.offset) (link s-16) (b-62400+65))
    (ptr s) q.release (write m (link s) (b+281))
def configured (b : Word) (s : Cpu) (q : Request) :=
  setup write (ptr s) q (allocated b s q)
def result (b : Word) (s : Cpu) (q : Request) :=
  reference write (release b s q) (ptr s) (out s) q (allocated b s q)

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m
  controls : t.mxcsr = s.mxcsr

def NewArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b+13488) (b+50) (ptr s) (frame s+32) (write (prepared s q) (link s) (b+50)) ∧ out u = frame s+48
def UndoArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-62400) (b+281) (ptr s) (frame s+48) (write (configured b s q) (link s) (b+281))

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 62400 ≤ b.toNat ∧ b.toNat + 16384 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 160 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (arg s) (out s) (clock s) q
  cNew : canonical (b+13488) = true
  cFree : canonical (b-62400) = true
  cExit : canonical (b+281) = true
  cUndo : canonical (b+271) = true
  cCopy : canonical (b+137) = true
  stack : ∀ i, i+8 ≤ 72 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  eventSpan : (arg s).toNat + 56 ≤ 2^64
  stateSpan : (ptr s).toNat + q.allocation.heap.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 56 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.allocation.heap.extent a
  stateRights : ∀ i, i+8 ≤ q.allocation.heap.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  clockApart : ∀ a, owned s q a → ¬Region (clock s) 8 a
  actionSpan : (out s).toNat + q.size ≤ 2^64
  clockSpan : (clock s).toNat + 8 ≤ 2^64
  extraAlign : (out s).toNat % 8 = 0 ∧ (clock s).toNat % 8 = 0
  actionApart : ∀ a, scratch s a ∨ Region (ptr s) q.allocation.heap.extent a →
    ¬Region (out s) q.size a
  table : read s.mem (ptr s+1296) = word (OnAccepted.start q)
  clockR : r.read (clock s) 8
  eventR : ∀ i, i+8 ≤ 56 → r.read (arg s+word i) 8
  actions : ∀ i, i+8 ≤ q.size → r.read (out s+word i) 8 ∧
    r.write (out s+word i) 8
  allocateEntry : ∀ u, NewArgs b s u q → ConnNew.X86_64.Boundary r (b+13488) u q.allocation
  releaseEntry : drop q → ∀ u, UndoArgs b s u q → ConnFree.X86_64.Boundary r (b-62400) u q.release

inductive Block where
  | code (path : List (Fin 65))
  | allocate
  | free

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .allocate => NewArgs b s u q ∧ ConnNew.X86_64.Boundary r (b+13488) u q.allocation ∧
      ConnNew.X86_64.Run r (b+13488) u v q.allocation
  | .free => drop q ∧ UndoArgs b s u q ∧ ConnFree.X86_64.Boundary r (b-62400) u q.release ∧
      ConnFree.X86_64.Run r (b-62400) u v q.release

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks

def finish : List Block := [.code exitPath]
def route (q : Request) : List Block :=
  .code startPath :: .allocate :: .code resumePath ::
  if offset q = 0 then .code smallPath ::
    (if room q < 24 then finish else .code refusePath :: finish)
  else .code copyPath ::
    (if room q < 32 then .code undoPath :: .free :: finish else .code adoptPath :: finish)

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

def Agrees (b : Word) (s t : Cpu) (q : Request) :=
  t.regs.rax = 0 ∧ t.mem = result b s q

end Libp2p.OnAccepted.X86_64
