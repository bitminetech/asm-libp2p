import Models.McPutX86_64Segments

namespace Libp2p.McPut.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def dropRights (r : Rights) : TopicGet.Scan.X86_64.Rights := ⟨r.read,r.write,r.execute⟩
def addRights (r : Rights) : IdxAdd.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

def save (b : Word) (s : Cpu) (m : Mem) := write m (link s) (b+38)
def free (b : Word) (s : Cpu) (m : Mem) :=
  write (write (write m (link s-56+32) (ptr s)) (link s-56+40) (arg s+32)) (link s-64) (b-112+31)
def del (b : Word) (s : Cpu) (m : Mem) := write m (link s-64) (b-112+97)
def removed (b : Word) (s : Cpu) (q : Request) :=
  evict McDropTail.X86_64.write write (save b s) (free b s) (del b s) (ptr s) q (saved s)
def indexed (b : Word) (s : Cpu) (q : Request) :=
  addIndex McDropTail.X86_64.write (ptr s) q (write (removed b s q) (link s) (b+59))
def filled (b : Word) (s : Cpu) (q : Request) :=
  fill write (ptr s) q (indexed b s q)
def cleared (b : Word) (s : Cpu) (q : Request) :=
  clear write (ptr s) q (filled b s q)
def result (b : Word) (s : Cpu) (q : Request) :=
  reference McDropTail.X86_64.write write (save b s) (free b s) (del b s) (fun m => write m (link s) (b+59)) (ptr s) q (saved s)

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m
  controls : t.mxcsr = s.mxcsr

def DropArgs (b : Word) (s u : Cpu) (_q : Request) :=
  AtCall s u (b-112) (b+38) (ptr s) (arg s+32) (save b s (saved s))
def AddArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-1936) (b+59) (indexBase (ptr s) q) (arg s+8) (write (removed b s q) (link s) (b+59))

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 1936 ≤ b.toNat ∧ b.toNat + 256 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 96 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  cDrop : canonical (b-112) = true
  cIndex : canonical (b-1936) = true
  cSkip : canonical (b+38) = true
  cExit : canonical (b+205) = true
  cLoop : canonical (b+178) = true
  stack : ∀ i, i+8 ≤ 24 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  inputSpan : (arg s).toNat + 144 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 144 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  privateStack : ∀ a, Region (link s-64) 64 a →
    ¬scratch s a ∧ ¬Region (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 144 → r.read (arg s+word i) 8
  dropEntry : full q → ∀ u, DropArgs b s u q → McDropTail.X86_64.Boundary (dropRights r) (b-112) u (dropRequest q)
  addEntry : ∀ u, AddArgs b s u q → IdxAdd.X86_64.Boundary (addRights r) (b-1936) u (insert q) q.cells

inductive Block where
  | code (path : List (Fin 57))
  | reset
  | remove
  | add

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .reset => Segment r b u (clearedTrace b s q q.tx) v
  | .remove => full q ∧ DropArgs b s u q ∧ McDropTail.X86_64.Boundary (dropRights r) (b-112) u (dropRequest q) ∧
      McDropTail.X86_64.Run (dropRights r) (b-112) u v (dropRequest q)
  | .add => AddArgs b s u q ∧ IdxAdd.X86_64.Boundary (addRights r) (b-1936) u (insert q) q.cells ∧
      IdxAdd.X86_64.Run (addRights r) (b-1936) u v (insert q) q.cells

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks

def finish (q : Request) : List Block :=
  if wraps q then [.code wrapPath,.code exitPath] else [.code exitPath]
def push (q : Request) : List Block :=
  .code indexPath :: .add :: .code reloadPath :: .code fillPath :: .reset :: .code testPath :: finish q
def route (q : Request) : List Block :=
  .code startPath :: (if full q then .code dropPath :: .remove :: push q else push q)

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

def Agrees (b : Word) (s t : Cpu) (q : Request) :=
  t.regs.rax = 0 ∧ t.mem = result b s q

end Libp2p.McPut.X86_64
