import Reference.MuxError
import Requirements.ConnClose

namespace Libp2p.MuxError

structure Args where
  state : Word
  input : Word
  actions : Word
  now : Word
  q : Request

def covers (p : Word) (size : Nat) (x : Word) := ∃ i, i < size ∧ x = p + word i
def disjoint (p : Word) (size : Nat) (r : Word) (n : Nat) :=
  ∀ x, covers p size x → ¬covers r n x
def Args.extent (a : Args) := a.q.extent
def Args.buffers (a : Args) : List (Word × Nat) :=
  [(a.state,a.extent),(a.input,8),(a.actions,a.q.capacity),(a.now,8)]
def Args.data (a : Args) (x : Word) := ∃ p n, (p,n) ∈ a.buffers ∧ covers p n x
def Args.writes (a : Args) (x : Word) :=
  covers a.state a.extent x ∨ covers a.actions a.q.capacity x


def Args.close (a : Args) (f : Word) : ConnClose.Args :=
  ⟨a.state,f+16,a.actions,a.now,request a.q⟩

structure Geometry (a : Args) : Prop where
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0
  separate : a.buffers.Pairwise fun p r => disjoint p.1 p.2 r.1 r.2
  valid : offset a.q + 1680 ≤ a.extent

structure Inputs (a : Args) (read : Word → Word) : Prop where
  selected : read a.input = word (offset a.q)

inductive Args.readWord (a : Args) : Word → Prop
  | selected : a.readWord a.input

inductive Args.editWord (a : Args) : Word → Prop

end Libp2p.MuxError
