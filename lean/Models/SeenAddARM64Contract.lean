import Models.SeenAddARM64Segments

namespace Libp2p.SeenAdd.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def ins (s : State) := (saved s).write64 (frame s+32) (out s)
def removed (_b : Word) (s : State) (q : Request) :=
  evict Memory.write32 Memory.write64 (ptr s) q (ins s)
def indexed (b : Word) (s : State) (q : Request) :=
  addIndex Memory.write32 (ptr s) q (removed b s q)
def returned (b : Word) (s : State) (q : Request) :=
  Memory.write64 (indexed b s q) (out s) (word q.head)
def filled (b : Word) (s : State) (q : Request) :=
  fill Memory.write64 (ptr s) q (returned b s q)
def result (_b : Word) (s : State) (q : Request) :=
  reference Memory.write32 Memory.write64 id id (ptr s) (out s) q (ins s)

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : ptr t = p
  input : arg t = src
  fp : t.readReg64 .x29 = frame s
  mem : t.mem = m

def DropArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b+46144) (b+64) (indexBase (ptr s) q) (arg s+32) (ins s) ∧
    out u = table (ptr s) q ∧ u.readReg64 .x3 = ptr s+1536
def AddArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-720) (b+88) (indexBase (ptr s) q) (arg s+8) (removed b s q)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 720 ≤ b.toNat ∧ b.toNat + 50000 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 48 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 48 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 63, s.readReg64 .lr ≠ b+word (4 * i.val)
  inputSpan : (arg s).toNat + 120 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 252 a ∧ ¬Contains (arg s) 120 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  outputSpan : (out s).toNat + 8 ≤ 2^64
  outputAlign : (out s).toNat % 8 = 0
  outputApart : ∀ a, scratch s a ∨ Contains (ptr s) q.extent a → ¬Contains (out s) 8 a
  inputR : ∀ i, i+8 ≤ 120 → s.mem.canRead (arg s+word i) 8 = true
  outputW : s.mem.canWrite (out s) 8 = true
  dropEntry : full q → ∀ u, DropArgs b s u q → SeenDropTail.ARM64.CallBoundary (b+46144) u (dropRequest q)
  addEntry : ∀ u, AddArgs b s u q → IdxAdd.ARM64.CallBoundary (b-720) u (insert q) q.cells

inductive Block where
  | code (path : List (Fin 63))
  | remove
  | add

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .remove => full q ∧ DropArgs b s u q ∧ SeenDropTail.ARM64.CallBoundary (b+46144) u (dropRequest q) ∧
      SeenDropTail.ARM64.Run (b+46144) u v (dropRequest q)
  | .add => AddArgs b s u q ∧ IdxAdd.ARM64.CallBoundary (b-720) u (insert q) q.cells ∧
      IdxAdd.ARM64.Run (b-720) u v (insert q) q.cells

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks

def finish (q : Request) : List Block :=
  if wraps q then [.code wrapPath,.code exitPath] else [.code exitPath]
def push (q : Request) : List Block :=
  .code indexPath :: .add :: .code reloadPath :: .code fillPath :: finish q
def route (q : Request) : List Block :=
  .code startPath :: (if full q then .code dropPath :: .remove :: push q else push q)

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

def Agrees (b : Word) (s t : State) (q : Request) :=
  ptr t = 0 ∧ t.mem = result b s q

end Libp2p.SeenAdd.ARM64
