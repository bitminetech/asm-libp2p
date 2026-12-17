import Models.McPutARM64Segments

namespace Libp2p.McPut.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def save (b : Word) (s : State) (m : Memory) :=
  (m.write64 (frame s-32) (frame s)).write64 (frame s-32+8) (b+40)
def free (s : State) (m : Memory) :=
  (m.write64 (frame s-32+16) (ptr s)).write64 (frame s-32+24) (arg s+32)
def removed (b : Word) (s : State) (q : Request) :=
  evict Memory.write32 Memory.write64 (save b s) (free s) id (ptr s) q (saved s)
def indexed (b : Word) (s : State) (q : Request) :=
  addIndex Memory.write32 (ptr s) q (removed b s q)
def filled (b : Word) (s : State) (q : Request) :=
  fill Memory.write64 (ptr s) q (indexed b s q)
def cleared (b : Word) (s : State) (q : Request) :=
  clear Memory.write64 (ptr s) q (filled b s q)
def result (b : Word) (s : State) (q : Request) :=
  reference Memory.write32 Memory.write64 (save b s) (free s) id id (ptr s) q (saved s)

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : ptr t = p
  input : arg t = src
  fp : t.readReg64 .x29 = frame s
  mem : t.mem = m

def DropArgs (b : Word) (s u : State) (_q : Request) :=
  AtCall s u (b-96) (b+40) (ptr s) (arg s+32) (saved s)
def AddArgs (b : Word) (s u : State) (q : Request) :=
  AtCall s u (b-1968) (b+64) (indexBase (ptr s) q) (arg s+8) (removed b s q)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 1968 ≤ b.toNat ∧ b.toNat + 256 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 64 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 60, s.readReg64 .lr ≠ b+word (4 * i.val)
  inputSpan : (arg s).toNat + 144 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 240 a ∧ ¬Contains (arg s) 144 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.extent a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  privateStack : ∀ a, Contains (frame s-32) 32 a →
    ¬scratch s a ∧ ¬Contains (ptr s) q.extent a
  inputR : ∀ i, i+8 ≤ 144 → s.mem.canRead (arg s+word i) 8 = true
  dropEntry : full q → ∀ u, DropArgs b s u q → McDropTail.ARM64.CallBoundary (b-96) u (dropRequest q)
  addEntry : ∀ u, AddArgs b s u q → IdxAdd.ARM64.CallBoundary (b-1968) u (insert q) q.cells

inductive Block where
  | code (path : List (Fin 60))
  | reset
  | remove
  | add

def Piece (b : Word) (s : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => Part b s q xs u v
  | .reset => Segment b u (clearedTrace b s q q.tx) v
  | .remove => full q ∧ DropArgs b s u q ∧ McDropTail.ARM64.CallBoundary (b-96) u (dropRequest q) ∧
      McDropTail.ARM64.Run (b-96) u v (dropRequest q)
  | .add => AddArgs b s u q ∧ IdxAdd.ARM64.CallBoundary (b-1968) u (insert q) q.cells ∧
      IdxAdd.ARM64.Run (b-1968) u v (insert q) q.cells

def Chain (b : Word) (s : State) (q : Request) (u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s q u w k ∧ Chain b s q w v ks

def finish (q : Request) : List Block :=
  if wraps q then [.code wrapPath,.code exitPath] else [.code exitPath]
def push (q : Request) : List Block :=
  .code indexPath :: .add :: .code reloadPath :: .code fillPath :: .reset :: .code testPath :: finish q
def route (q : Request) : List Block :=
  .code startPath :: (if full q then .code dropPath :: .remove :: push q else push q)

def Run (b : Word) (s t : State) (q : Request) := Chain b s q s t (route q)

def Agrees (b : Word) (s t : State) (q : Request) :=
  ptr t = 0 ∧ t.mem = result b s q

end Libp2p.McPut.ARM64
