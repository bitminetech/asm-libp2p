import Reference.MplexFrame
import Requirements.MuxError
import Requirements.MuxEndFrame
import Requirements.StreamNew

namespace Libp2p.MplexFrame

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
  [(a.state,a.extent),(a.input,24),(a.actions,a.q.capacity),(a.now,8)]
def Args.data (a : Args) (x : Word) := ∃ p n, (p,n) ∈ a.buffers ∧ covers p n x
def Args.writes (a : Args) (x : Word) :=
  covers a.state a.extent x ∨ covers a.actions a.q.capacity x


def Args.connection (a : Args) := a.state + word (offset a.q)
def Args.row (a : Args) := a.state + lookup a.q
def Args.gossip (a : Args) :=
  a.state + (a.q.finish.kill.free.peer * 184 + word a.q.finish.kill.free.peers)
def Args.failure (a : Args) : MuxError.Args := ⟨a.state,a.input,a.actions,a.now,a.q.error⟩
def closing (q : Request) := malformed q = false ∧ 3 ≤ (flag q).toNat ∧ lookup q ≠ 0 ∧ q.length = 0

structure Geometry (a : Args) : Prop where
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0
  separate : a.buffers.Pairwise fun p r => disjoint p.1 p.2 r.1 r.2
  valid : offset a.q + 1680 ≤ a.extent
  start : 2008 ≤ offset a.q
  search : malformed a.q = false → MuxFind.Valid (query a.q)
  create : malformed a.q = false → flag a.q = 0 → lookup a.q = 0 →
    StreamNew.Valid a.q.stream ∧ a.q.stream.extent = a.extent ∧
    StreamNew.conn a.q.stream = word (offset a.q) ∧ a.q.stream.wire = wire a.q ∧
    a.q.stream.flags = 0
  endFrame : closing a.q → MuxEndFrame.Valid a.q.finish ∧ a.q.finish.extent = a.extent ∧
    a.q.finish.connection = offset a.q ∧ a.q.finish.current = index a.q ∧
    a.q.finish.flags = signal a.q ∧ a.q.finish.live = 1 ∧
    StreamKill.slot a.q.finish.kill = lookup a.q

structure Inputs (a : Args) (read : Word → Word) : Prop where
  selected : read a.input = word (offset a.q)
  header : read (a.input+8) = a.q.header
  length : read (a.input+16) = a.q.length
  head : malformed a.q = false → read (a.connection+1520) = MuxFind.headIndex a.q.chain

inductive Args.readWord (a : Args) : Word → Prop
  | selected : a.readWord a.input
  | header : a.readWord (a.input+8)
  | length : a.readWord (a.input+16)
  | stateWord {p : Word} (h : ∀ x, covers p 8 x → covers a.state a.extent x) : a.readWord p

inductive Args.editWord (a : Args) : Word → Prop
  | field {i : Nat} (h : i = 1464 ∨ i = 1472 ∨ i = 1480) : a.editWord (a.connection+word i)

end Libp2p.MplexFrame
