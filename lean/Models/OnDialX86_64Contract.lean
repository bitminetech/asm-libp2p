import Models.OnDialX86_64Segments

namespace Libp2p.OnDial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ins (s : Cpu) := write (saved s) (frame s+16) (out s)
def flag (s : Cpu) (q : Request) := write (ins s) (frame s+32) q.allocation.flags
def prepared (s : Cpu) (q : Request) := write (flag s q) (frame s+40) q.allocation.now
def called (b : Word) (s : Cpu) (q : Request) :=
  { s with regs := {s.regs with rsp := link s, rsi := frame s+32, rdx := frame s+48}, rip := b+74960, mem := write (prepared s q) (link s) (b+58) }
def allocated (b : Word) (s : Cpu) (q : Request) :=
  ConnNew.X86_64.result (b+74960) (called b s q) q.allocation
def release (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  ConnFree.reference write ConnFree.X86_64.zero32
    (fun w => write (write w (link s-8) q.release.heap.offset) (link s-16) (b-928+65))
    (ptr s) q.release (write m (link s) (b+378))
def configured (b : Word) (s : Cpu) (q : Request) :=
  setup write Mem.write (ptr s) q (allocated b s q)
def result (b : Word) (s : Cpu) (q : Request) :=
  reference write Mem.write (release b s q) (ptr s) (out s) q (allocated b s q)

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
  AtCall s u (b+74960) (b+58) (ptr s) (frame s+32) (write (prepared s q) (link s) (b+58)) ∧ out u = frame s+48
def UndoArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-928) (b+378) (ptr s) (frame s+48) (write (configured b s q) (link s) (b+378))

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 928 ≤ b.toNat ∧ b.toNat + 81920 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 160 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (arg s) (out s) (clock s) q
  cNew : canonical (b+74960) = true
  cFree : canonical (b-928) = true
  cExit : canonical (b+378) = true
  cUndo : canonical (b+368) = true
  cCopy : canonical (b+153) = true
  stack : ∀ i, i+8 ≤ 72 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  eventSpan : (arg s).toNat + 128 ≤ 2^64
  stateSpan : (ptr s).toNat + q.allocation.heap.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 128 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.allocation.heap.extent a
  stateRights : ∀ i, i+8 ≤ q.allocation.heap.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  clockApart : ∀ a, owned s q a → ¬Region (clock s) 8 a
  actionSpan : (out s).toNat + q.size ≤ 2^64
  clockSpan : (clock s).toNat + 8 ≤ 2^64
  extraAlign : (out s).toNat % 8 = 0 ∧ (clock s).toNat % 8 = 0
  actionApart : ∀ a, scratch s a ∨ Region (ptr s) q.allocation.heap.extent a →
    ¬Region (out s) q.size a
  table : read s.mem (ptr s+1296) = word (OnDial.start q)
  clockR : r.read (clock s) 8
  idR : ∀ i, i < q.idLen → r.read (arg s+64+word i) 1
  idW : ∀ i, offset q ≠ 0 → i < q.idLen → r.write (row (ptr s) q+80+word i) 1
  expected : ∀ i, i < q.idLen → s.mem.read (arg s+64+word i) = q.expected i
  cLoop : canonical (b+200) = true
  cCheck : canonical (b+222) = true
  cTcp : canonical (b+252) = true
  eventR : ∀ i, i+8 ≤ 128 → r.read (arg s+word i) 8
  actions : ∀ i, i+8 ≤ q.size → r.read (out s+word i) 8 ∧
    r.write (out s+word i) 8
  allocateEntry : ∀ u, NewArgs b s u q → ConnNew.X86_64.Boundary r (b+74960) u q.allocation
  releaseEntry : drop q → ∀ u, UndoArgs b s u q → ConnFree.X86_64.Boundary r (b-928) u q.release

inductive Block where
  | code (index : Nat) (path : List (Fin 90))
  | allocate
  | free

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code index xs => AtIndex index r b s q xs u v
  | .allocate => NewArgs b s u q ∧ ConnNew.X86_64.Boundary r (b+74960) u q.allocation ∧
      ConnNew.X86_64.Run r (b+74960) u v q.allocation
  | .free => drop q ∧ UndoArgs b s u q ∧ ConnFree.X86_64.Boundary r (b-928) u q.release ∧
      ConnFree.X86_64.Run r (b-928) u v q.release

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks

def finish : List Block := [.code 0 exitPath]
def copying : Nat → List Block
  | 0 => [.code 0 [46,47]]
  | n+1 => .code n loopPath :: copying n

def route (q : Request) : List Block :=
  .code 0 startPath :: .allocate :: .code 0 resumePath ::
  if offset q = 0 then .code 0 smallPath ::
    (if room q < 32 then finish else .code 0 failurePath :: finish)
  else .code 0 copyPath :: (copying q.idLen ++ .code 0 checkPath ::
    (if q.transport = 0 then .code 0 tcpPath ::
      (if room q < 56 then .code 0 undoPath :: .free :: finish else .code 0 dialPath :: finish)
     else .code 0 quicPath :: finish))

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

def Agrees (b : Word) (s t : Cpu) (q : Request) :=
  t.regs.rax = 0 ∧ t.mem = result b s q

end Libp2p.OnDial.X86_64
