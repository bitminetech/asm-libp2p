import Models.SeenAddX86_64Segments

namespace Libp2p.SeenAdd.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ins (s : Cpu) := write (saved s) (frame s+16) (out s)
def dropRights (r : Rights) : TopicGet.Scan.X86_64.Rights := ⟨r.read,r.write,r.execute⟩
def addRights (r : Rights) : IdxAdd.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

def removed (b : Word) (s : Cpu) (q : Request) :=
  evict SeenDropTail.X86_64.write write (ptr s) q (if full q then write (ins s) (link s) (b+63) else ins s)
def indexed (b : Word) (s : Cpu) (q : Request) :=
  addIndex SeenDropTail.X86_64.write (ptr s) q (write (removed b s q) (link s) (b+84))
def returned (b : Word) (s : Cpu) (q : Request) :=
  write (indexed b s q) (out s) (word q.head)
def filled (b : Word) (s : Cpu) (q : Request) :=
  fill write (ptr s) q (returned b s q)
def result (b : Word) (s : Cpu) (q : Request) :=
  reference SeenDropTail.X86_64.write write (fun m => write m (link s) (b+63)) (fun m => write m (link s) (b+84)) (ptr s) (out s) q (ins s)

structure AtCall (s t : Cpu) (target back p src : Word) (m : Mem) : Prop where
  pc : t.rip = target
  running : t.ms = none
  sp : t.regs.rsp = link s
  ret : ret t = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m
  controls : t.mxcsr = s.mxcsr

def DropArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b+49360) (b+63) (indexBase (ptr s) q) (arg s+32) (write (ins s) (link s) (b+63)) ∧
    out u = table (ptr s) q ∧ u.regs.rcx = ptr s+1536
def AddArgs (b : Word) (s u : Cpu) (q : Request) :=
  AtCall s u (b-624) (b+84) (indexBase (ptr s) q) (arg s+8) (write (removed b s q) (link s) (b+84))

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 624 ≤ b.toNat ∧ b.toNat + 50000 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 48 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  cDrop : canonical (b+49360) = true
  cIndex : canonical (b-624) = true
  cSkip : canonical (b+63) = true
  cExit : canonical (b+215) = true
  stack : ∀ i, i+8 ≤ 40 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  inputSpan : (arg s).toNat + 120 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 120 a ∧ ¬Region s.regs.rsp 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  outputSpan : (out s).toNat + 8 ≤ 2^64
  outputAlign : (out s).toNat % 8 = 0
  outputApart : ∀ a, scratch s a ∨ Region (ptr s) q.extent a → ¬Region (out s) 8 a
  inputR : ∀ i, i+8 ≤ 120 → r.read (arg s+word i) 8
  outputW : r.write (out s) 8
  dropEntry : full q → ∀ u, DropArgs b s u q → SeenDropTail.X86_64.Boundary (dropRights r) (b+49360) u (dropRequest q)
  addEntry : ∀ u, AddArgs b s u q → IdxAdd.X86_64.Boundary (addRights r) (b-624) u (insert q) q.cells

inductive Block where
  | code (path : List (Fin 58))
  | remove
  | add

def Piece (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => Part r b s q xs u v
  | .remove => full q ∧ DropArgs b s u q ∧ SeenDropTail.X86_64.Boundary (dropRights r) (b+49360) u (dropRequest q) ∧
      SeenDropTail.X86_64.Run (dropRights r) (b+49360) u v (dropRequest q)
  | .add => AddArgs b s u q ∧ IdxAdd.X86_64.Boundary (addRights r) (b-624) u (insert q) q.cells ∧
      IdxAdd.X86_64.Run (addRights r) (b-624) u v (insert q) q.cells

def Chain (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece r b s q u w k ∧ Chain r b s q w v ks

def finish (q : Request) : List Block :=
  if wraps q then [.code wrapPath,.code exitPath] else [.code exitPath]
def push (q : Request) : List Block :=
  .code indexPath :: .add :: .code reloadPath :: .code fillPath :: finish q
def route (q : Request) : List Block :=
  .code startPath :: (if full q then .code dropPath :: .remove :: push q else push q)

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Chain r b s q s t (route q)

def Agrees (b : Word) (s t : Cpu) (q : Request) :=
  t.regs.rax = 0 ∧ t.mem = result b s q

end Libp2p.SeenAdd.X86_64
