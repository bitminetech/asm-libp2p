import Reference.CtlPrune
import Requirements.PbNext
import Requirements.MeshRemove

namespace Libp2p.CtlPrune

structure Args where
  input : Word
  request : Word
  topics : Word
  cells : Word
  q : Request

def covers (p : Word) (size : Nat) (x : Word) := ∃ i, i < size ∧ x = p + word i
def disjoint (p : Word) (size : Nat) (r : Word) (n : Nat) :=
  ∀ x, covers p size x → ¬covers r n x

def Args.source (a : Args) := a.input + word a.q.offset
def Args.cursor (a : Args) (n : Nat) := a.source + word n
def Args.chunk (a : Args) (n : Nat) := a.input + word ((a.q.offset+n)/8*8)
def Args.topic (a : Args) (i : Nat) := a.topics + word (456*i)
def Args.cell (a : Args) (i : Nat) := a.cells + word (64*i)
def Args.buffers (a : Args) : List (Word × Nat) :=
  [(a.input,a.q.offset+a.q.input.length),(a.request,48),(a.topics,456*a.q.count),(a.cells,64*a.q.count)]
def Args.data (a : Args) (x : Word) :=
  ∃ p n, (p,n) ∈ a.buffers ∧ covers p n x

structure Geometry (a : Args) : Prop where
  input : PbNext.Valid a.q.toRequest
  count : a.q.count ≤ 4096
  names : ∀ i, i < a.q.count → (a.q.row i).name.length ≤ 256
  consistent : ∀ i, i < a.q.count → joined (a.q.row i) → (a.q.row i).mesh.mesh ≠ 0
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0
  separate : a.buffers.Pairwise fun p r => disjoint p.1 p.2 r.1 r.2

def Header (a : Args) (read : Word → Word) :=
  read a.request = word a.q.offset ∧ read (a.request+8) = word a.q.input.length ∧
  read (a.request+16) = word a.q.count ∧ read (a.request+24) = a.q.defaultMs ∧
  read (a.request+32) = a.q.now ∧ read (a.request+40) = a.q.scoring

structure Inputs (a : Args) (read : Word → Word) (byteAt : Word → BitVec 8) : Prop where
  header : Header a read
  payload : ∀ j, j < a.q.input.length → byteAt (a.cursor j) = PbNext.byteAt a.q.toRequest j
  records : ∀ i, i < a.q.count → MeshRemove.Inputs read (a.cell i) (a.topic i)
    (a.request+32) (a.request+40) (a.q.row i).mesh
  sizes : ∀ i, i < a.q.count → read (a.topic i+16) = word (a.q.row i).name.length
  names : ∀ i, i < a.q.count → ∀ j, j < (a.q.row i).name.length →
    byteAt (a.topic i+32+word j) = ((a.q.row i).name[j]?.getD 0).toBitVec
  backoff : ∀ i, i < a.q.count → read (a.cell i+16) = (a.q.row i).backoff

def Output (p : Profile) (a : Args) (read : Word → Word) :=
  ∀ i, i < a.q.count →
    let r := (reference p a.q).2 i
    read (a.cell i+40) = r.failure ∧ read (a.cell i) = r.member ∧
    read (a.topic i+288) = r.mesh ∧ read (a.cell i+16) = r.backoff

def edits (a : Args) (i : Nat) (x : Word) :=
  covers (a.cell i+16) 8 x ∨ (joined (a.q.row i) ∧
    (covers (a.cell i+40) 8 x ∨ covers (a.cell i) 8 x ∨ covers (a.topic i+288) 8 x))

def Args.writes (a : Args) (x : Word) := ∃ i, target a.q = some i ∧ edits a i x

end Libp2p.CtlPrune
